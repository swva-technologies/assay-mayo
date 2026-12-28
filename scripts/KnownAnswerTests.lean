import Assay.Kat
import MAYO

/-!
# Known-answer tests

`lake exe kat` checks each parameter set against the official `.rsp` file
`kat/reference/PQCsignKAT_<sk bytes>_<set>.rsp` (fetched by `scripts/fetch_kat.sh`) with
`Assay.Kat.Runner`: the layout, the harness's seeds and messages, the keys, the signed
messages, verification and rejection cases. The environment variables `KAT_KEYGEN_TESTS`,
`KAT_SIGN_TESTS`, `KAT_VERIFY_TESTS`, `KAT_REJECT_TESTS`, `KAT_FIRST` and `KAT_FILES` choose
how much to run.
-/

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

/-- The parameter sets the runner checks. -/
def schemes : List SignatureScheme := MAYO.allParamSets.map scheme

def main : IO Unit := do
  Runner.run (← Runner.Config.fromEnv { katDir := "kat/reference" }) schemes
