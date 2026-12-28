/-
  MAYO on Assay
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
require assay from git "https://github.com/swva-technologies/assay" @ "acfe707015d8f488e35ecd018f9616ea62f10fb2"

@[default_target]
lean_lib MAYO where
  srcDir := "."
  globs := #[.andSubmodules `MAYO]

-- Known-answer tests (`lake exe kat`), on the Assay runner.
lean_exe kat where
  root := `KnownAnswerTests
  srcDir := "scripts"
