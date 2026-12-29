/-
  assay-mayo - MAYO signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import MAYO.Verify
public import Assay.RandomOracle.Embed
public import Assay.RandomOracle.Sampling

/-!
# Unforgeability without signing queries

MAYO is hash-and-sign: a signature `(s, salt)` verifies when `P*(s) + L(Λ, s) = t`, where `t`
and the seed of `Λ` are read from `h = SHAKE256(SHAKE256(M) ‖ salt)`. With that outer hash
modelled as a random oracle into byte strings of `h`'s length, a forger that asks no signatures
(EUF-NMA) and makes at most `q` hash queries yields a solver that inverts the public map (with
its linear term) at a uniform `h`, with the factor `q + 1` (Assay's
`prEvent_romImpl_withFinal_eq`). The inner hash of the message is a fixed function, part of the
hash input.

## Main definitions

* `ParamSet.verifyDigest`: verification against a given `h`; `verify` is it at
  `h = SHAKE256(SHAKE256(M) ‖ salt)` (`verify_eq_verifyDigest`).
* `ParamSet.nmaExperiment`: the EUF-NMA experiment with the outer hash as a random oracle.
* `ParamSet.inversionExperiment`: inverting the public map of a generated key at a uniform `h`,
  the problem the bound reduces to (no hardness is assumed).
* `ParamSet.embedSolver`: the solver built from a forger.

## Main results

* `ParamSet.prEvent_nmaExperiment_le`: EUF-NMA ≤ `(q + 1)` times the solver's inversion
  probability.
-/

@[expose] public section

open OracleComp OracleSpec Assay.RandomOracle VCVio.Algorithms Assay.Kat.Bytes

namespace MAYO

namespace ParamSet

variable (p : ParamSet)

/-- The length of `h`: the bytes of `t`, then the 32 bytes of `Λ`'s key and counter block. -/
def hashBytes : ℕ := p.mBytes + 32

/-- Verify the signature `sig` under the compact public key `pk` against a given `h`. -/
def verifyDigest (pk sig h : ByteArray) : Bool :=
  if pk.size != p.publicKeyBytes || sig.size != p.signatureBytes then false else
  let (n, m, k) := (p.n, p.m, p.k)
  let (p1, p2) := p.expandP1P2 (pk.extract 0 pkSeedBytes)
  let p3 := decode (pk.extract pkSeedBytes pk.size) (triangle p.o * m)
  let t := decode h m
  let lam := decode (Rijndael.ctrXorKeystream .aes128 (slice h p.mBytes 16)
    (slice h (p.mBytes + 16) 16) (n * m / 2)) (n * m)
  let s := decode sig (k * n)
  let ss := (Array.range k).map fun i => slice s (i * n) n
  p.evalPublicMap p1 p2 p3 lam ss == t

/-- The digest of a message: `SHAKE256(M)` at the digest's length. -/
def messageDigest (msg : ByteArray) : ByteArray := Keccak.shake256 msg p.digestBytes

/-- The input of the outer hash: the digest of the message, then the signature's salt. -/
def hashInput (msg sig : ByteArray) : ByteArray :=
  p.messageDigest msg ++ slice sig (nibbleBytes (p.n * p.k)) p.saltBytes

/-- Verification is verification against `h = SHAKE256(SHAKE256(M) ‖ salt)`. -/
theorem verify_eq_verifyDigest (pk msg sig : ByteArray) :
    p.verify pk msg sig =
      p.verifyDigest pk sig (Keccak.shake256 (p.hashInput msg sig) p.hashBytes) :=
  rfl

/-- Values of the outer hash: byte strings of `h`'s length. -/
abbrev Digest : Type := {b : ByteArray // b.size = p.hashBytes}

/-- The oracles of a forger: uniform sampling and the outer hash as a random oracle. -/
abbrev oracles : OracleSpec (ℕ ⊕ ByteArray) := unifSpec + (ByteArray →ₒ p.Digest)

/-- The public key of a uniform secret seed. -/
noncomputable def publicKey : ProbComp ByteArray := do
  let seed ← $ᵗ {b : ByteArray // b.size = p.skSeedBytes}
  pure (p.publicKeyOf seed.val)
/-- **The EUF-NMA experiment in the random-oracle model.** The forger gets a public key and
outputs a message and a signature; the verifier hashes the message's digest and the signature's
salt with the random oracle and checks the signature against that `h`. -/
noncomputable def nmaExperiment
    (A : ByteArray → OracleComp p.oracles (ByteArray × ByteArray)) : ProbComp Bool := do
  let pk ← p.publicKey
  (simulateQ (ByteArray →ₒ p.Digest).romImpl (do
    let z ← A pk
    let d ← (liftM (p.oracles.query (.inr (p.hashInput z.1 z.2))) :
      OracleComp p.oracles p.Digest)
    pure (p.verifyDigest pk z.2 d.val))).run' ∅

/-- **Inverting the public map at a uniform `h`**: the solver gets a generated public key and a
uniform `h` (which fixes `t` and `Λ`), and wins when its output verifies against that `h`. -/
noncomputable def inversionExperiment (solver : ByteArray → p.Digest → ProbComp ByteArray) :
    ProbComp Bool := do
  let pk ← p.publicKey
  let y ← $ᵗ p.Digest
  let sig ← solver pk y
  pure (p.verifyDigest pk sig y.val)

/-- The forger with its output replaced by the hash input and the signature. -/
def pointForger (A : ByteArray → OracleComp p.oracles (ByteArray × ByteArray)) (pk : ByteArray) :
    OracleComp p.oracles (ByteArray × ByteArray) :=
  (fun z => (p.hashInput z.1 z.2, z.2)) <$> A pk

/-- **The inversion solver built from a forger**: embed the target `h` at a guessed fresh
hash query of the forger, and output its signature. -/
noncomputable def embedSolver (q : ℕ)
    (A : ByteArray → OracleComp p.oracles (ByteArray × ByteArray)) (pk : ByteArray)
    (y : p.Digest) : ProbComp ByteArray :=
  Prod.fst <$> embedReduction q (p.pointForger A pk) y

/-- **EUF-NMA of MAYO in the random-oracle model.** A forger that asks no signatures and makes at
most `q` hash queries forges with probability at most `q + 1` times the probability that
`embedSolver q A` inverts the public map (with its linear term) of a generated key at a
uniform `h`. -/
theorem prEvent_nmaExperiment_le (q : ℕ)
    (A : ByteArray → OracleComp p.oracles (ByteArray × ByteArray))
    (hA : ∀ pk, (A pk).IsQueryBoundP (fun t => t.isRight = true) q) :
    Pr{let b ← p.nmaExperiment A}[b = true] ≤
      (q + 1) * Pr{let b ← p.inversionExperiment (p.embedSolver q A)}[b = true] := by
  -- For each public key, the forger with its hash input as output is Assay's `withFinal`
  -- shape; the embedding theorem gives the factor `q + 1`, and dropping the guess's success
  -- leaves the solver's win. The public key is then averaged over.
  have hkey : ∀ pk, Pr{let b ← (simulateQ (ByteArray →ₒ p.Digest).romImpl (do
        let z ← A pk
        let d ← (liftM (p.oracles.query (.inr (p.hashInput z.1 z.2))) :
          OracleComp p.oracles p.Digest)
        pure (p.verifyDigest pk z.2 d.val))).run' ∅}[b = true] ≤
      (q + 1) * Pr{let b ← (do
        let y ← ($ᵗ p.Digest : ProbComp p.Digest)
        let sig ← p.embedSolver q A pk y
        pure (p.verifyDigest pk sig y.val))}[b = true] := by
    intro pk
    have hcomp : (do
        let z ← A pk
        let d ← (liftM (p.oracles.query (.inr (p.hashInput z.1 z.2))) :
          OracleComp p.oracles p.Digest)
        pure (p.verifyDigest pk z.2 d.val)) =
        (fun z => p.verifyDigest pk z.2.1 z.2.2.val) <$> withFinal (p.pointForger A pk) := by
      simp [withFinal, pointForger, map_bind, bind_map_left]
    rw [hcomp, simulateQ_map, StateT.run'_map']
    simp only [Functor.map_map]
    refine (prEvent_romImpl_withFinal_eq q (p.pointForger A pk) ?_
      (fun sig y => p.verifyDigest pk sig y.val = true)).le.trans ?_
    · unfold pointForger
      rw [map_eq_bind_pure_comp]
      exact isQueryBoundP_bind_le (n := q) (m := 0) (hA pk) (fun _ _ => by simp) (by omega)
    gcongr
    refine (prEvent_mono_of_support _ _ _ fun r _ h => h.2).trans_eq ?_
    simp [embedGame, embedSolver, map_bind]
  unfold nmaExperiment inversionExperiment
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun pk => ?_
  rw [mul_left_comm]
  gcongr
  exact hkey pk

end ParamSet

end MAYO
