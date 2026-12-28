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
   into it (VCVio's `Rijndael.ctrXorKeystream`);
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

/-- `Mᵢ`, the `m × o` matrix (columns of `m`-vectors) `Mᵢ[:, c] = Σ_a vᵢ[a] L[a, c]` of the
vinegar vector `vi` (`n - o` elements), plus `Λ_v O + Λ_o` for `i = 0` (`first`): the linear
term `L(Λ, s)` folded into `M₀` (Algorithm 7). -/
def mMat (e : Expanded) (lm lam vi : ByteArray) (first : Bool) : ByteArray := Id.run do
  let (v, o, m) := (p.v, p.o, p.m)
  let mut mi := ByteArray.mk (Array.replicate (o * m) 0)
  for a in [0:v] do
    for c in [0:o] do
      mi := axpy mi (c * m) vi[a]! lm ((a * o + c) * m) m
  if first then
    for c in [0:o] do
      for a in [0:v] do
        mi := axpy mi (c * m) e.o[a * o + c]! lam (a * m) m
      mi := addInto mi (c * m) lam ((v + c) * m) m
  return mi

/-- The target `y = t - Σᵢ E_{i0} Λ vᵢ - Σ_{i ≤ j} E_{ij} uᵢⱼ` of the vinegar vectors `vs`, with
`uᵢᵢ = vᵢᵀ P₁ vᵢ` and `uᵢⱼ = vᵢᵀ P₁ vⱼ + vⱼᵀ P₁ vᵢ` (Algorithm 7, lines 25–39). -/
def targetVector (e : Expanded) (lam t : ByteArray) (vs : Array ByteArray) : ByteArray :=
  Id.run do
  let (v, m, k) := (p.v, p.m, p.k)
  let ws := vs.map (p.p1Times e)
  let mut y := t
  for i in [0:k] do
    y := addInto y 0 (p.mulE i 0 (p.dot vs[i]! lam v)) 0 m
    for j in [i:k] do
      let u := if i == j then p.dot vs[i]! ws[i]! v else
        addInto (p.dot vs[i]! ws[j]! v) 0 (p.dot vs[j]! ws[i]! v) 0 m
      y := addInto y 0 (p.mulE i j u) 0 m
  return y

/-- The matrix `A` (`k o` columns, each an `m`-vector) of the matrices `ms`: column `c` of
block `i` is `Σⱼ E_{ij} Mⱼ[:, c]` (`Z` is symmetric: the reference adds `E_{ij} Mⱼ` to block
`i` and `E_{ij} Mᵢ` to block `j` for `i ≤ j`). -/
def systemColumns (ms : Array ByteArray) : ByteArray := Id.run do
  let (o, m, k) := (p.o, p.m, p.k)
  let mut aCols := ByteArray.mk (Array.replicate (k * o * m) 0)
  for i in [0:k] do
    for j in [0:k] do
      for c in [0:o] do
        aCols := addInto aCols ((i * o + c) * m) (p.mulE i j (slice ms[j]! (c * m) m)) 0 m
  return aCols

/-- The linear system `A x = y` of one signing attempt, from the vinegar vectors `vs` (each
`n - o` elements), `L`, `Λ` (`n` columns) and the target `t`. -/
def linearSystem (e : Expanded) (lm lam t : ByteArray) (vs : Array ByteArray) :
    ByteArray × ByteArray :=
  let ms := (Array.range p.k).map fun i => p.mMat e lm lam vs[i]! (i == 0)
  (p.systemColumns ms, p.targetVector e lam t vs)

/-- The columns of `A` as rows: entry `(row, col)` at `row · k o + col`. -/
def rowsOfColumns (aCols : ByteArray) : ByteArray :=
  let (cols, m) := (p.k * p.o, p.m)
  ⟨Array.ofFn (n := m * cols) fun idx => aCols[(idx.val % cols) * m + idx.val / cols]!⟩

/-- The signature vectors `sᵢ = (vᵢ + O xᵢ) ‖ xᵢ`, concatenated, from the vinegar vectors `vs`
and the oil parts `x` (`k o` elements). -/
def signatureVectors (e : Expanded) (vs : Array ByteArray) (x : ByteArray) : ByteArray :=
  let (v, o) := (p.v, p.o)
  ⟨Array.ofFn (n := p.k * p.n) fun j =>
    let (i, a) := (j.val / p.n, j.val % p.n)
    if a < v then
      (List.range o).foldl (fun acc c => acc ^^^ gmul e.o[a * o + c]! x[i * o + c]!) (vs[i]!)[a]!
    else x[i * o + (a - v)]!⟩

/-- One signing attempt, counter `ctr`, given the expanded key, `L`, the digest, the salt, `t`
and `Λ`: the vinegar vectors and the randomness from
`SHAKE256(digest ‖ salt ‖ seed_sk ‖ ctr)`, the linear system and `SampleSolution`; the
signature if it gives a solution of `A x = y`. -/
def signAttempt (e : Expanded) (lm digest salt t lam : ByteArray) (ctr : Nat) :
    Option ByteArray :=
  let (v, o, m, k) := (p.v, p.o, p.m, p.k)
  let vBytes := Keccak.shake256 (digest ++ salt ++ e.skSeed ++ ByteArray.mk #[ctr.toUInt8])
    (k * p.vBytes + p.rBytes)
  let vs := (Array.range k).map fun i => decode (slice vBytes (i * p.vBytes) p.vBytes) v
  let r := decode (slice vBytes (k * p.vBytes) p.rBytes) (k * o)
  let (aCols, y) := p.linearSystem e lm lam t vs
  match sampleSolution m (k * o) (p.rowsOfColumns aCols) y r with
  | none => none
  | some x =>
    -- Accept only a solution: `A x = y`.
    if p.dot x aCols (k * o) == y then some (encode (p.signatureVectors e vs x) ++ salt)
    else none

/-- Sign `msg` under the compact secret key `skSeed` with the randomizer `rnd` (`R` of
Algorithm 7, `salt_bytes` bytes): the first successful attempt of the counters
`0, …, 255`; `none` if all fail. -/
def sign (skSeed msg rnd : ByteArray) : Option ByteArray :=
  let (n, m) := (p.n, p.m)
  let e := p.expand skSeed
  let digest := Keccak.shake256 msg p.digestBytes
  let salt := Keccak.shake256 (digest ++ rnd ++ skSeed) p.saltBytes
  let h := Keccak.shake256 (digest ++ salt) (p.mBytes + 32)
  let t := decode h m
  let lam := decode (Rijndael.ctrXorKeystream .aes128 (slice h p.mBytes 16)
    (slice h (p.mBytes + 16) 16) (n * m / 2)) (n * m)
  (List.range 256).findSome? (p.signAttempt e (p.lMat e) digest salt t lam)

end ParamSet

end MAYO
