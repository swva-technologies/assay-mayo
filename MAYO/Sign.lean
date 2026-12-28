/-
  assay-mayo - MAYO signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import MAYO.KeyGen
public import MAYO.Whipping

/-!
# Signing

The specification's `MAYO.Sign` (Algorithm 7) on the compact secret key, as the reference's
`mayo_sign_signature` runs it, executable on byte arrays:

1. the digest `SHAKE256(M)`, the salt `SHAKE256(digest ‖ R ‖ seed_sk)` for the randomizer `R`,
   and `SHAKE256(digest ‖ salt)`, which gives the target `t` and the key and IV of `Λ`;
2. `Λ`, an `m × n` matrix, from AES-128 in counter mode with that IV, the block counter XORed
   into it (`lambdaStream`);
3. for `ctr = 0, …, 255`: the vinegar vectors `v₀, …, v_{k-1}` and the randomness `r` from
   `SHAKE256(digest ‖ salt ‖ seed_sk ‖ ctr)`, the linear system `A x = y` of the whipped map
   with the linear term folded into `M₀`, and the specification's `SampleSolution`, until it
   succeeds;
4. `sᵢ = (vᵢ + O xᵢ) ‖ xᵢ`, and the signature `s ‖ salt`.

An `m`-vector is `m` consecutive elements, one per byte; a matrix with `m` rows is stored
column by column, each column an `m`-vector.
-/

@[expose] public section

namespace MAYO

open VCVio.Algorithms Assay.Kat.Bytes

/-- The `m`-vector at `off` in `b`. -/
@[inline] def slice (b : ByteArray) (off len : Nat) : ByteArray := b.extract off (off + len)

/-- The 16-byte block `iv ⊕ i`, `i` written big-endian over the whole block. -/
def xorCounterBlock (iv : ByteArray) (i : Nat) : ByteArray :=
  ⟨Array.ofFn (n := 16) fun j => iv[j.val]! ^^^ ((i >>> (8 * (15 - j.val))) % 256).toUInt8⟩

/-- The first `len` bytes of AES-128 under `key` of the blocks `iv ⊕ 0, iv ⊕ 1, …` (the
specification's `AES-128-CTR(seed, iv, l)`, the reference's `derive_lambda`). -/
def lambdaStream (key iv : ByteArray) (len : Nat) : ByteArray :=
  let w := Rijndael.expandKey .aes128 key
  let blocks := (len + 15) / 16
  (Nat.fold blocks (fun i _ out => out ++ Rijndael.encryptWithSchedule .aes128 w
    (xorCounterBlock iv i)) ByteArray.empty).extract 0 len

/-- The inverse of a nonzero element of `GF(16)` (and `0` for `0`). -/
def ginv (a : UInt8) : UInt8 := Id.run do
  for b in [1:16] do
    if gmul a b.toUInt8 == 1 then return b.toUInt8
  return 0

/-- The specification's `SampleSolution` (Algorithm 2) on the `m × ko` matrix `A`, given row
by row, the target `y` and the randomness `r`: the echelon form of `(A | y - A r)` with
leading ones (Algorithm 1), `none` if `A` has rank below `m`, else back-substitution into
`r`. -/
def sampleSolution (m cols : Nat) (a : ByteArray) (y r : ByteArray) : Option ByteArray :=
  Id.run do
  let w := cols + 1
  -- The augmented matrix `(A | y - A r)`, row by row.
  let mut b := ByteArray.mk (Array.replicate (m * w) 0)
  for i in [0:m] do
    let mut acc := y[i]!
    for c in [0:cols] do
      b := b.set! (i * w + c) a[i * cols + c]!
      acc := acc ^^^ gmul a[i * cols + c]! r[c]!
    b := b.set! (i * w + cols) acc
  -- Echelon form with leading ones.
  let mut pivotRow := 0
  for col in [0:w] do
    if pivotRow < m then
      let mut found := none
      for i in [pivotRow:m] do
        if found.isNone && b[i * w + col]! != 0 then found := some i
      match found with
      | none => pure ()
      | some next =>
        for c in [0:w] do
          let t := b[pivotRow * w + c]!
          b := b.set! (pivotRow * w + c) b[next * w + c]!
          b := b.set! (next * w + c) t
        let inv := ginv b[pivotRow * w + col]!
        for c in [0:w] do
          b := b.set! (pivotRow * w + c) (gmul inv b[pivotRow * w + c]!)
        for i in [pivotRow + 1:m] do
          let f := b[i * w + col]!
          if f != 0 then
            for c in [0:w] do
              b := b.set! (i * w + c) (b[i * w + c]! ^^^ gmul f b[pivotRow * w + c]!)
        pivotRow := pivotRow + 1
  -- Rank `m`: the last row of `A` is not zero.
  let mut lastZero := true
  for c in [0:cols] do
    if b[(m - 1) * w + c]! != 0 then lastZero := false
  if m = 0 || lastZero then return none
  -- Back-substitution.
  let mut x := r
  for k in [0:m] do
    let row := m - 1 - k
    let mut lead := cols
    for c in [0:cols] do
      if lead == cols && b[row * w + c]! != 0 then lead := c
    let yr := b[row * w + cols]!
    x := x.set! lead (x[lead]! ^^^ yr)
    for i in [0:m] do
      b := b.set! (i * w + cols) (b[i * w + cols]! ^^^ gmul yr b[i * w + lead]!)
  return some x

namespace ParamSet

variable (p : ParamSet)

/-- `Lⱼ = (P₁ⱼ + P₁ⱼᵀ) O + P₂ⱼ` for every `j` (`(n - o) × o` entries, row by row): entry
`(a, c)` is `P₂[a, c] + Σ_{b > a} P₁[a, b] O[b, c] + Σ_{b < a} P₁[b, a] O[b, c]`. -/
def lMat (e : Expanded) : ByteArray := Id.run do
  let (v, o, m) := (p.v, p.o, p.m)
  let mut acc := e.p2
  for a in [0:v] do
    for b in [a + 1:v] do
      let src := triIndex v a b * m
      for c in [0:o] do
        -- `P₁[a, b]` into row `a` with `O[b, c]`, and into row `b` with `O[a, c]`.
        acc := axpy acc ((a * o + c) * m) e.o[b * o + c]! e.p1 src m
        acc := axpy acc ((b * o + c) * m) e.o[a * o + c]! e.p1 src m
  return acc

/-- `w[r] = Σ_{c ≥ r} P₁[r, c] x[c]` for a vector `x` of `n - o` elements (`n - o`
`m`-vectors). -/
def p1Times (e : Expanded) (x : ByteArray) : ByteArray := Id.run do
  let (v, m) := (p.v, p.m)
  let mut w := ByteArray.mk (Array.replicate (v * m) 0)
  for r in [0:v] do
    for c in [r:v] do
      w := axpy w (r * m) x[c]! e.p1 (triIndex v r c * m) m
  return w

/-- `Σ_r x[r] w[r]` for `len` elements `x` and `m`-vectors `w`. -/
def dot (x w : ByteArray) (len : Nat) : ByteArray := Id.run do
  let mut acc := ByteArray.mk (Array.replicate p.m 0)
  for r in [0:len] do
    acc := axpy acc 0 x[r]! w (r * p.m) p.m
  return acc

/-- The linear system of one signing attempt, from the vinegar vectors `vs` (each `n - o`
elements), `L`, `Λ` (`n` columns) and the target `t`: the matrix `A` (`k o` columns, each an
`m`-vector) and `y` (Algorithm 7, lines 25–39). -/
def linearSystem (e : Expanded) (lm lam t : ByteArray) (vs : Array ByteArray) :
    ByteArray × ByteArray := Id.run do
  let (v, o, m, k) := (p.v, p.o, p.m, p.k)
  -- `Mᵢ[:, c] = Σ_a vᵢ[a] L[a, c]`, and `M₀ += Λ_v O + Λ_o`.
  let mut ms : Array ByteArray := #[]
  for i in [0:k] do
    let mut mi := ByteArray.mk (Array.replicate (o * m) 0)
    for a in [0:v] do
      for c in [0:o] do
        mi := axpy mi (c * m) (vs[i]!)[a]! lm ((a * o + c) * m) m
    if i == 0 then
      for c in [0:o] do
        for a in [0:v] do
          mi := axpy mi (c * m) e.o[a * o + c]! lam (a * m) m
        mi := addInto mi (c * m) lam ((v + c) * m) m
    ms := ms.push mi
  let ws := vs.map (p.p1Times e)
  let mut y := t
  let mut aCols := ByteArray.mk (Array.replicate (k * o * m) 0)
  for i in [0:k] do
    y := addInto y 0 (p.mulE i 0 (p.dot vs[i]! lam v)) 0 m
    for j in [i:k] do
      let u := if i == j then p.dot vs[i]! ws[i]! v else
        addInto (p.dot vs[i]! ws[j]! v) 0 (p.dot vs[j]! ws[i]! v) 0 m
      y := addInto y 0 (p.mulE i j u) 0 m
      for c in [0:o] do
        aCols := addInto aCols ((i * o + c) * m) (p.mulE i j (slice ms[j]! (c * m) m)) 0 m
        if i != j then
          aCols := addInto aCols ((j * o + c) * m) (p.mulE i j (slice ms[i]! (c * m) m)) 0 m
  return (aCols, y)

/-- The columns of `A` as rows: entry `(row, col)` at `row · k o + col`. -/
def rowsOfColumns (aCols : ByteArray) : ByteArray :=
  let (cols, m) := (p.k * p.o, p.m)
  ⟨Array.ofFn (n := m * cols) fun idx => aCols[(idx.val % cols) * m + idx.val / cols]!⟩

/-- Sign `msg` under the compact secret key `skSeed` with the randomizer `rnd` (`R` of
Algorithm 7, `salt_bytes` bytes); `none` if all 256 attempts fail. -/
def sign (skSeed msg rnd : ByteArray) : Option ByteArray := Id.run do
  let (n, v, o, m, k) := (p.n, p.v, p.o, p.m, p.k)
  let e := p.expand skSeed
  let lm := p.lMat e
  let digest := Keccak.shake256 msg p.digestBytes
  let salt := Keccak.shake256 (digest ++ rnd ++ skSeed) p.saltBytes
  let h := Keccak.shake256 (digest ++ salt) (p.mBytes + 32)
  let t := decode h m
  let lam := decode (lambdaStream (slice h p.mBytes 16) (slice h (p.mBytes + 16) 16)
    (n * m / 2)) (n * m)
  for ctr in [0:256] do
    let vBytes := Keccak.shake256 (digest ++ salt ++ skSeed ++ ByteArray.mk #[ctr.toUInt8])
      (k * p.vBytes + p.rBytes)
    let vs := (Array.range k).map fun i => decode (slice vBytes (i * p.vBytes) p.vBytes) v
    let r := decode (slice vBytes (k * p.vBytes) p.rBytes) (k * o)
    let (aCols, y) := p.linearSystem e lm lam t vs
    match sampleSolution m (k * o) (p.rowsOfColumns aCols) y r with
    | none => pure ()
    | some x =>
      let mut s := ByteArray.empty
      for i in [0:k] do
        let mut vi := vs[i]!
        for a in [0:v] do
          for c in [0:o] do
            vi := vi.set! a (vi[a]! ^^^ gmul e.o[a * o + c]! x[i * o + c]!)
        s := s ++ vi ++ slice x (i * o) o
      return some (encode s ++ salt)
  return none

end ParamSet

end MAYO
