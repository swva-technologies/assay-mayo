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

/-- The runner's view of one parameter set. Key generation, signing and verification are not
modelled yet, so only the files' layout and the harness's seeds and messages can be checked
(run with zero key, signature, verification and rejection tests). -/
def scheme (p : MAYO.ParamSet) : SignatureScheme where
  name := p.name
  rspFile := System.FilePath.mk s!"PQCsignKAT_{p.secretKeyBytes}_{p.name}.rsp"
  publicKeyBytes := p.publicKeyBytes
  secretKeyBytes := p.secretKeyBytes
  signatureLength := .fixed p.signatureBytes
  keygen _ := none
  sign _ _ _ := none
  verify _ _ _ := false
  signedLayout := .signatureFirst

/-- The parameter sets the runner checks. -/
def schemes : List SignatureScheme := MAYO.allParamSets.map scheme

def main : IO Unit := do
  Runner.run (← Runner.Config.fromEnv { katDir := "kat/reference" }) schemes
