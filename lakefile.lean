/-
  MAYO on Assay
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

import Lake
open Lake DSL

package assayMayo where
  version := v!"0.1.0"
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`weak.linter.docPrime, true⟩
  ]

-- The Assay framework at a pinned commit; Mathlib and VCVio come through it at its pins.
-- Keep `lean-toolchain` equal to Assay's, and pin `.github/workflows/lean4-build.yml` to the
-- same commit.
require assay from git "https://github.com/swva-technologies/assay" @ "363a416b42ae7669f1e08332fc3cbe9135e230e7"

@[default_target]
lean_lib MAYO where
  srcDir := "."
  globs := #[.andSubmodules `MAYO]

-- Known-answer tests (`lake exe kat`), on the Assay runner.
lean_exe kat where
  root := `KnownAnswerTests
  srcDir := "scripts"

-- Differential tests against the reference implementation, built by
-- `scripts/build_reference.sh` under the sanitizers.
lean_exe diff where
  root := `Differential
  srcDir := "scripts"
