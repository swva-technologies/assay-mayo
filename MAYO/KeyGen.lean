/-
  assay-mayo - MAYO signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import MAYO.Field
public import MAYO.Parameters
public import VCVio.Algorithms.Keccak
public import VCVio.Algorithms.Rijndael

/-!
# Key generation

The reference's compact key generation (`mayo_keypair_compact`), executable on byte arrays.
From the secret seed `seed_sk` (`salt_bytes` bytes):

1. `SHAKE256(seed_sk)` gives the 16-byte public seed `seed_pk` and the secret matrix `O`
   (`n - o` rows of `o` elements, row by row);
2. AES-128 in counter mode under `seed_pk` (`aesCtr`) gives `P₁` (`m` upper-triangular
   `(n - o) × (n - o)` matrices) and `P₂` (`m` matrices `(n - o) × o`), stored entry by entry,
   each entry the vector of its `m` coordinates;
3. `P₃ = Upper(Oᵀ (P₁ O + P₂))` (`compute_P3`, `m_upper`).

The compact public key is `seed_pk ‖ P₃`, the compact secret key `seed_sk`.
-/

@[expose] public section

namespace MAYO

open VCVio.Algorithms Assay.Kat.Bytes

/-- The first `len` bytes of AES-128 in counter mode under `key` from the zero counter block
(the reference's `AES_128_CTR`): block `i` encrypts twelve zero bytes followed by `i` as a
big-endian 32-bit word. VCVio's `Rijndael.ctrKeystream`. -/
def aesCtr (key : ByteArray) (len : Nat) : ByteArray :=
  Rijndael.ctrKeystream .aes128 key ⟨Array.replicate 16 0⟩ len

/-- The material expanded from the secret seed, with `O`, `P₁` and `P₂` unpacked (one element
per byte). -/
structure Expanded where
  /-- The secret seed. -/
  skSeed : ByteArray
  /-- The public seed. -/
  pkSeed : ByteArray
  /-- `O`, unpacked: entry `(i, j)` at `i o + j`. -/
  o : ByteArray
  /-- `P₁`, unpacked: entry `(i, k)`, `i ≤ k`, at `triIndex v i k · m`. -/
  p1 : ByteArray
  /-- `P₂`, unpacked: entry `(i, j)` at `(i o + j) · m`. -/
  p2 : ByteArray

namespace ParamSet

variable (p : ParamSet)

/-- `P₁` and `P₂` from the public seed, unpacked. -/
def expandP1P2 (pkSeed : ByteArray) : ByteArray × ByteArray :=
  let stream := aesCtr pkSeed (p.p1Bytes + p.p2Bytes)
  (decode stream (2 * p.p1Bytes),
    decode (stream.extract p.p1Bytes (p.p1Bytes + p.p2Bytes)) (2 * p.p2Bytes))

/-- Expand the secret seed: `SHAKE256` for the public seed and `O`, AES-128-CTR for `P₁` and
`P₂`. -/
def expand (skSeed : ByteArray) : Expanded :=
  let h := Keccak.shake256 skSeed (pkSeedBytes + p.oBytes)
  let pkSeed := h.extract 0 pkSeedBytes
  let (p1, p2) := p.expandP1P2 pkSeed
  { skSeed, pkSeed, o := decode (h.extract pkSeedBytes h.size) (p.v * p.o), p1, p2 }

/-- `P₁ O + P₂` (`(n - o) × o` entries, row by row), `P₁` read as an upper-triangular
matrix. -/
def p1OPlusP2 (e : Expanded) : ByteArray := Id.run do
  let (v, o, m) := (p.v, p.o, p.m)
  let mut acc := e.p2
  for i in [0:v] do
    for k in [i:v] do
      let src := triIndex v i k * m
      for j in [0:o] do
        acc := axpy acc ((i * o + j) * m) e.o[k * o + j]! e.p1 src m
  return acc

/-- `P₃ = Upper(Oᵀ T)` for `T = P₁ O + P₂`: the `o × o` product, then its upper-triangular
form (entry `(a, b)`, `a < b`, is the sum of the entries `(a, b)` and `(b, a)`), row by row. -/
def p3 (e : Expanded) (tMat : ByteArray) : ByteArray := Id.run do
  let (v, o, m) := (p.v, p.o, p.m)
  let mut x := ByteArray.mk (Array.replicate (o * o * m) 0)
  for a in [0:o] do
    for i in [0:v] do
      let c := e.o[i * o + a]!
      for b in [0:o] do
        x := axpy x ((a * o + b) * m) c tMat ((i * o + b) * m) m
  let mut out := ByteArray.mk (Array.replicate (triangle o * m) 0)
  for a in [0:o] do
    for b in [a:o] do
      let off := triIndex o a b * m
      out := addInto out off x ((a * o + b) * m) m
      if a < b then out := addInto out off x ((b * o + a) * m) m
  return out

/-- The compact public key of a secret seed: `seed_pk ‖ P₃`. -/
def publicKeyOf (skSeed : ByteArray) : ByteArray :=
  let e := p.expand skSeed
  e.pkSeed ++ encode (p.p3 e (p.p1OPlusP2 e))

end ParamSet

end MAYO
