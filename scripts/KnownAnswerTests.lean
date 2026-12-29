/-
  assay-mayo - MAYO signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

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

open Assay.Kat MAYO.KatScheme

def main : IO Unit := do
  Runner.run (← Runner.Config.fromEnv { katDir := "kat/reference" }) schemes
