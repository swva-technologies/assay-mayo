import MAYO

/-!
# Headline statement freeze

Each `example` restates a headline theorem of `MAYO` and proves it by the theorem itself.
If a pull request changes what a headline theorem claims, this file stops compiling, and the
edit to it is where reviewers see the change of claim. CI runs
`lake env lean scripts/HeadlineStatements.lean`. List each theorem of `docs/API_SURFACE.md`
here as it is proved.
-/

-- The sizes computed from the parameters are the reference's constants.
example :
    MAYO.allParamSets.map (fun p => (p.name, [p.mBytes, p.oBytes, p.vBytes, p.rBytes,
      p.p1Bytes, p.p2Bytes, p.p3Bytes, p.secretKeyBytes, p.publicKeyBytes,
      p.signatureBytes])) = MAYO.referenceSizes :=
  MAYO.sizes_eq_reference

-- The sizes computed from the parameters are the specification's Table 2.1.
example :
    MAYO.allParamSets.map (fun p => (p.name, p.secretKeyBytes, p.publicKeyBytes,
      p.signatureBytes, MAYO.kilobytes p.expandedSecretKeyBytes,
      MAYO.kilobytes p.expandedPublicKeyBytes)) = MAYO.sizeTable :=
  MAYO.sizes_eq_table
