/-
  assay-mayo - MAYO signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import Assay.Kat.Scheme
public import MAYO.KeyGen
public import MAYO.Sign
public import MAYO.Verify

/-!
# The parameter sets as executable signature schemes

Each parameter set as an `Assay.Kat.SignatureScheme`: key generation from `salt_bytes` bytes of
the NIST generator (`MAYO.ParamSet.publicKeyOf`), signing with a randomizer `R` of `salt_bytes`
bytes drawn after the keys (`MAYO.ParamSet.sign`), and verification (`MAYO.ParamSet.verify`),
with the reference's sizes and its signed-message layout (signature first). The known-answer
tests (`scripts/KnownAnswerTests.lean`) and the differential tests against the reference
(`scripts/Differential.lean`) both run these.
-/

@[expose] public section

namespace MAYO.KatScheme

open Assay.Kat

/-- The runner's view of one parameter set: key generation from `salt_bytes` bytes of the
NIST generator (`MAYO.ParamSet.publicKeyOf`), signing with a randomizer `R` of `salt_bytes`
bytes drawn after the keys (`MAYO.ParamSet.sign`), and verification
(`MAYO.ParamSet.verify`). Besides the runner's generic rejection cases, verification must
refuse the signature with the last bit of its salt flipped. -/
def scheme (p : MAYO.ParamSet) : SignatureScheme where
  name := p.name
  rspFile := System.FilePath.mk s!"PQCsignKAT_{p.secretKeyBytes}_{p.name}.rsp"
  publicKeyBytes := p.publicKeyBytes
  secretKeyBytes := p.secretKeyBytes
  signatureLength := .fixed p.signatureBytes
  keygen rng :=
    let (seed, rng) := Harness.nist.draw rng p.skSeedBytes
    some ((p.publicKeyOf seed, seed), rng)
  sign sk msg rng := p.sign sk msg (Harness.nist.draw rng p.saltBytes).1
  verify pk msg sig := p.verify pk msg sig
  rejectionCases pk msg sig :=
    [⟨"the last bit of the salt flipped", pk, msg,
      SignatureScheme.flipBit sig (8 * sig.size - 1)⟩]
  signedLayout := .signatureFirst

/-- The four parameter sets, as the runners check them. -/
def schemes : List SignatureScheme := MAYO.allParamSets.map scheme

end MAYO.KatScheme
