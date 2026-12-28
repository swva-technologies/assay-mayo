/-
  assay-mayo - MAYO signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

/-!
# Parameter sets

The four parameter sets of MAYO round 3: `MAYO_1` and `MAYO_2` (NIST level 1), `MAYO_3`
(level 3) and `MAYO_5` (level 5), all over `GF(16)`. A parameter set fixes `n` variables, `m`
equations, an oil space of dimension `o`, `k` copies of the oil-and-vinegar map in the whipped
map `P*`, and the salt and digest lengths.

The byte sizes are computed from the parameters with the specification's formulas (§ 2.1.1)
and proved equal to the reference's `mayo_constants.h` (`sizes_eq_reference`) and to the
specification's Table 2.1 (`sizes_eq_table`).
-/

@[expose] public section

namespace MAYO

/-- The bytes of `k` elements of `GF(16)`, packed two to a byte: `⌈k/2⌉`. -/
def nibbleBytes (k : Nat) : Nat := (k + 1) / 2

/-- The number of entries of an upper-triangular `k × k` matrix. -/
def triangle (k : Nat) : Nat := k * (k + 1) / 2

/-- The public-key seed length (every parameter set). -/
def pkSeedBytes : Nat := 16

/-- One parameter set. -/
structure ParamSet where
  /-- The parameter set's name, as in the reference and its KAT file names. -/
  name : String
  /-- The number of variables. -/
  n : Nat
  /-- The number of equations. -/
  m : Nat
  /-- The dimension of the oil space. -/
  o : Nat
  /-- The number of vectors in a signature (the whipping parameter). -/
  k : Nat
  /-- The salt length in bytes; also the length of the secret seed and of `R`. -/
  saltBytes : Nat
  /-- The message digest length in bytes. -/
  digestBytes : Nat
  deriving DecidableEq, Repr

/-- `MAYO_1`: smaller public key, larger signature (level 1). -/
def mayo1 : ParamSet := ⟨"MAYO_1", 88, 80, 8, 10, 24, 32⟩
/-- `MAYO_2`: smaller signature, larger public key (level 1). -/
def mayo2 : ParamSet := ⟨"MAYO_2", 86, 64, 13, 5, 24, 32⟩
/-- `MAYO_3` (level 3). -/
def mayo3 : ParamSet := ⟨"MAYO_3", 118, 108, 10, 11, 32, 48⟩
/-- `MAYO_5` (level 5). -/
def mayo5 : ParamSet := ⟨"MAYO_5", 154, 142, 12, 12, 40, 64⟩

namespace ParamSet

variable (p : ParamSet)

/-- The number of vinegar variables, `n - o`. -/
def v : Nat := p.n - p.o

/-- The secret seed length: the salt length. -/
def skSeedBytes : Nat := p.saltBytes
/-- Bytes of a vector of `m` field elements (a digest target `t`). -/
def mBytes : Nat := nibbleBytes p.m
/-- Bytes of the secret matrix `O`, `(n - o) × o`: `⌈(n - o) o / 2⌉`. -/
def oBytes : Nat := nibbleBytes (p.v * p.o)
/-- Bytes of a vinegar vector: `⌈(n - o) / 2⌉`. -/
def vBytes : Nat := nibbleBytes p.v
/-- Bytes of the randomness for the solution sampler: `⌈k o / 2⌉`. -/
def rBytes : Nat := nibbleBytes (p.k * p.o)
/-- Bytes of `P₁`: `m` upper-triangular `(n - o) × (n - o)` matrices. -/
def p1Bytes : Nat := p.m * triangle p.v / 2
/-- Bytes of `P₂` (and of `L`): `m` matrices `(n - o) × o`. -/
def p2Bytes : Nat := p.m * (p.v * p.o) / 2
/-- Bytes of `P₃`: `m` upper-triangular `o × o` matrices. -/
def p3Bytes : Nat := p.m * triangle p.o / 2

/-- The compact secret key: the secret seed. -/
def secretKeyBytes : Nat := p.skSeedBytes
/-- The compact public key: the public seed and `P₃`. -/
def publicKeyBytes : Nat := pkSeedBytes + p.p3Bytes
/-- The signature: `n k` field elements and the salt. -/
def signatureBytes : Nat := nibbleBytes (p.n * p.k) + p.saltBytes
/-- The expanded secret key: the seed, `O`, `P₁` and `L`. -/
def expandedSecretKeyBytes : Nat := p.skSeedBytes + p.oBytes + p.p1Bytes + p.p2Bytes
/-- The expanded public key: `P₁`, `P₂` and `P₃`. -/
def expandedPublicKeyBytes : Nat := p.p1Bytes + p.p2Bytes + p.p3Bytes

end ParamSet

/-- Every parameter set of the specification, in the reference's order. -/
def allParamSets : List ParamSet := [mayo1, mayo2, mayo3, mayo5]

/-- The byte sizes of the reference's `include/mayo_constants.h`, per parameter set: name,
`m_bytes`, `O_bytes`, `v_bytes`, `r_bytes`, `P1_bytes`, `P2_bytes`, `P3_bytes`, `csk_bytes`,
`cpk_bytes`, `sig_bytes`. -/
def referenceSizes : List (String × List Nat) :=
  [("MAYO_1", [40, 320, 40, 40, 129600, 25600, 1440, 24, 1456, 464]),
   ("MAYO_2", [32, 475, 37, 33, 86432, 30368, 2912, 24, 2928, 239]),
   ("MAYO_3", [54, 540, 54, 55, 317844, 58320, 2970, 32, 2986, 681]),
   ("MAYO_5", [71, 852, 71, 72, 720863, 120984, 5538, 40, 5554, 964])]

/-- The sizes computed from the parameters are the reference's constants. -/
theorem sizes_eq_reference :
    allParamSets.map (fun p => (p.name, [p.mBytes, p.oBytes, p.vBytes, p.rBytes, p.p1Bytes,
      p.p2Bytes, p.p3Bytes, p.secretKeyBytes, p.publicKeyBytes, p.signatureBytes])) =
      referenceSizes := by
  decide +kernel

/-- Table 2.1 of the specification: name, secret key, public key and signature in bytes, and
the expanded secret and public keys in kilobytes (1 KB = 1024 B, rounded up). -/
def sizeTable : List (String × Nat × Nat × Nat × Nat × Nat) :=
  [("MAYO_1", 24, 1456, 464, 152, 153), ("MAYO_2", 24, 2928, 239, 115, 117),
   ("MAYO_3", 32, 2986, 681, 368, 371), ("MAYO_5", 40, 5554, 964, 823, 828)]

/-- Bytes to kilobytes, rounded up. -/
def kilobytes (b : Nat) : Nat := (b + 1023) / 1024

/-- The sizes computed from the parameters are the specification's Table 2.1. -/
theorem sizes_eq_table :
    allParamSets.map (fun p => (p.name, p.secretKeyBytes, p.publicKeyBytes, p.signatureBytes,
      kilobytes p.expandedSecretKeyBytes, kilobytes p.expandedPublicKeyBytes)) = sizeTable := by
  decide +kernel

end MAYO
