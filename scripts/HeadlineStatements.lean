/-
  assay-mayo - MAYO signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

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

-- Honest signatures verify, for every parameter set.
example {p : MAYO.ParamSet} (hp : p ∈ MAYO.allParamSets) (skSeed msg rnd sig : ByteArray)
    (h : p.sign skSeed msg rnd = some sig) : p.verify (p.publicKeyOf skSeed) msg sig = true :=
  MAYO.verify_sign_of_mem hp skSeed msg rnd sig h

-- Honest signatures verify, for every parameter set with `o ≤ n`, `k > 0` and `m` even.
example (p : MAYO.ParamSet) (hon : p.o ≤ p.n) (hk : 0 < p.k) (hm : p.m % 2 = 0)
    (skSeed msg rnd sig : ByteArray) (h : p.sign skSeed msg rnd = some sig) :
    p.verify (p.publicKeyOf skSeed) msg sig = true :=
  p.verify_sign hon hk hm skSeed msg rnd sig h

-- EUF-NMA in the random-oracle model: at most `q + 1` times the probability that the named
-- solver inverts the public map at a uniform `h`.
example (p : MAYO.ParamSet) (q : ℕ)
    (A : ByteArray → OracleComp p.oracles (ByteArray × ByteArray))
    (hA : ∀ pk, (A pk).IsQueryBoundP (fun t => t.isRight = true) q) :
    Pr{let b ← p.nmaExperiment A}[b = true] ≤
      (q + 1) * Pr{let b ← p.inversionExperiment (p.embedSolver q A)}[b = true] :=
  p.prEvent_nmaExperiment_le q A hA

-- EUF-CMA in the random-oracle model, under the named simulator assumption: at most `qH + 1`
-- times the probability that the named solver inverts the public map, plus the named collision
-- finder's advantage against the message digest, plus `ε`.
example (p : MAYO.ParamSet) (adv : SignatureAlg.UnforgeableAdversary p.sigAlg) {qS qH : ℕ}
    {ε : ENNReal}
    (hS : ∀ pk, (adv.main pk).IsQueryBoundP
      (fun t => Assay.RandomOracle.cmaSignQuery p.cmaHashSpec ByteArray ByteArray t = true) qS)
    (hH : ∀ pk, (adv.main pk).IsQueryBoundP
      (fun t => Assay.RandomOracle.cmaHashQuery p.cmaHashSpec ByteArray ByteArray t = true) qH)
    (hsim : p.SimulatesSigner adv.main ε) :
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom p.cmaHashSpec) adv ≤
      (qH + 1) * Pr{let b ← p.inversionExperiment (p.embedSolver qH
          (p.overlayNmaForger adv.main))}[b = true] +
        CollisionResistance.crAdvantage p.messageDigest (p.collisionFinder adv.main) + ε :=
  p.unforgeableAdvantage_le adv hS hH hsim
