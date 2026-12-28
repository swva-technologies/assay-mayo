/-
  assay-mayo - MAYO signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import MAYO.Sign

/-!
# Verification

The specification's `MAYO.Verify` (Algorithm 8) on the compact public key, as the reference's
`mayo_verify` runs it, executable on byte arrays: expand `P₁`, `P₂` from the public seed, read
`P₃`, derive `t` and `Λ` from the digest and the signature's salt, and accept when
`P*(s) + L(Λ, s) = t`, where

`P*(s) + L(Λ, s) = Σᵢ E_{i0} Λ sᵢ + Σ_{i ≤ j} E_{ij} uᵢⱼ`,
`uᵢᵢ = sᵢᵀ P sᵢ`, `uᵢⱼ = sᵢᵀ P sⱼ + sⱼᵀ P sᵢ` (`i < j`),

for the upper-triangular `n × n` matrices `P = [[P₁, P₂], [0, P₃]]`. Inputs of the wrong
length are refused.
-/

@[expose] public section

namespace MAYO

open VCVio.Algorithms Assay.Kat.Bytes

namespace ParamSet

variable (p : ParamSet)

/-- `w[r] = Σ_{c ≥ r} P[r, c] x[c]` for a vector `x` of `n` elements (`n` `m`-vectors), where
`P = [[P₁, P₂], [0, P₃]]` with `P₁`, `P₂`, `P₃` unpacked as in `Expanded` (`P₃` upper
triangular, entry `(a, b)` at `triIndex o a b · m`). -/
def pTimes (p1 p2 p3 x : ByteArray) : ByteArray := Id.run do
  let (v, o, m) := (p.v, p.o, p.m)
  let mut w := ByteArray.mk (Array.replicate (p.n * m) 0)
  for r in [0:v] do
    for c in [r:v] do
      w := axpy w (r * m) x[c]! p1 (triIndex v r c * m) m
    for c in [0:o] do
      w := axpy w (r * m) x[v + c]! p2 ((r * o + c) * m) m
  for a in [0:o] do
    for b in [a:o] do
      w := axpy w ((v + a) * m) x[v + b]! p3 (triIndex o a b * m) m
  return w

/-- `P*(s) + L(Λ, s)` for the signature vectors `ss` (each `n` elements). -/
def evalPublicMap (p1 p2 p3 lam : ByteArray) (ss : Array ByteArray) : ByteArray := Id.run do
  let (n, m, k) := (p.n, p.m, p.k)
  let ws := ss.map (p.pTimes p1 p2 p3)
  let mut y := ByteArray.mk (Array.replicate m 0)
  for i in [0:k] do
    y := addInto y 0 (p.mulE i 0 (p.dot ss[i]! lam n)) 0 m
    for j in [i:k] do
      let u := if i == j then p.dot ss[i]! ws[i]! n else
        addInto (p.dot ss[i]! ws[j]! n) 0 (p.dot ss[j]! ws[i]! n) 0 m
      y := addInto y 0 (p.mulE i j u) 0 m
  return y

/-- Verify the signature `sig` of `msg` under the compact public key `pk`. -/
def verify (pk msg sig : ByteArray) : Bool :=
  if pk.size != p.publicKeyBytes || sig.size != p.signatureBytes then false else
  let (n, m, k) := (p.n, p.m, p.k)
  let (p1, p2) := p.expandP1P2 (pk.extract 0 pkSeedBytes)
  let p3 := decode (pk.extract pkSeedBytes pk.size) (triangle p.o * m)
  let sBytes := nibbleBytes (n * k)
  let salt := slice sig sBytes p.saltBytes
  let digest := Keccak.shake256 msg p.digestBytes
  let h := Keccak.shake256 (digest ++ salt) (p.mBytes + 32)
  let t := decode h m
  let lam := decode (Rijndael.ctrXorKeystream .aes128 (slice h p.mBytes 16)
    (slice h (p.mBytes + 16) 16) (n * m / 2)) (n * m)
  let s := decode sig (k * n)
  let ss := (Array.range k).map fun i => slice s (i * n) n
  p.evalPublicMap p1 p2 p3 lam ss == t

end ParamSet

end MAYO
