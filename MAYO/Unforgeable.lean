/-
  assay-mayo - MAYO signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import MAYO.Security
public import Assay.RandomOracle.Overlay
public import VCVio.CryptoFoundations.HardnessAssumptions.CollisionResistance

/-!
# Unforgeability under chosen messages, under a named simulation assumption

The scheme in the random-oracle model: a uniform salt, `h` from the random oracle at
`SHAKE256(M) ‖ salt`, the reference's signing on that `h` (`signDigest`, which is `sign` at
`h = SHAKE256(SHAKE256(M) ‖ salt)`, `sign_eq_signDigest`), and verification against the oracle's
`h`. The reference derives the salt as `SHAKE256(SHAKE256(M) ‖ R ‖ seed_sk)` from a fresh `R`;
the scheme here draws it uniformly.

Chosen-message security reduces to no-message security through a simulator that signs from the
public key alone (`simSign`): it draws a salt, the signature vectors `s` and the 32 bytes of
`h` that seed `Λ`, computes `t = P*(s) + L(Λ, s)`, and programs `h` at `SHAKE256(M) ‖ salt` to
`t ‖ seed`. That the scheme's signatures look like the simulator's is **assumed**
(`SimulatesSigner`): MAYO redraws the vinegar with the salt fixed, as round-3 UOV does, and no
published proof covers it. With the simulator as signer, Assay's overlay reduction
(`signerGame_progSigner_le`) gives a no-message forger. Its bad event, the judge asking a
programmed input, needs the forgery's message digest to equal a signed message's: a collision of
`SHAKE256` at the digest's length, which the named finder `collisionFinder` outputs.

## Main definitions

* `ParamSet.sigAlg`: the scheme in the random-oracle model.
* `ParamSet.simSign`: the signing simulator; `ParamSet.SimulatesSigner`: the assumption.
* `ParamSet.overlayNmaForger`: the no-message forger built from a chosen-message forger.
* `ParamSet.collisionFinder`: the collision finder for the message digest built from it.

## Main results

* `ParamSet.signerGame_simSign_le`: the simulator's game is at most the no-message game of
  `overlayNmaForger` plus the collision finder's advantage.
* `ParamSet.unforgeableAdvantage_le`: EUF-CMA ≤ `(qH + 1)` times inversion by the named solver,
  plus the collision finder's advantage, plus the assumption's `ε`.
-/

@[expose] public section

open OracleComp OracleSpec Assay.RandomOracle VCVio.Algorithms Assay.Kat.Bytes
  CollisionResistance

namespace MAYO

namespace ParamSet

variable (p : ParamSet)

/-- Sign, as `sign`, with the salt `salt` and against a given `h`. -/
def signDigest (skSeed msg salt h : ByteArray) : Option ByteArray :=
  let (n, m) := (p.n, p.m)
  let e := p.expand skSeed
  let digest := Keccak.shake256 msg p.digestBytes
  let t := decode h m
  let lam := decode (Rijndael.ctrXorKeystream .aes128 (slice h p.mBytes 16)
    (slice h (p.mBytes + 16) 16) (n * m / 2)) (n * m)
  (List.range 256).findSome? (p.signAttempt e (p.lMat e) digest salt t lam)

/-- Signing is signing with the salt `SHAKE256(SHAKE256(M) ‖ R ‖ seed_sk)` against
`h = SHAKE256(SHAKE256(M) ‖ salt)`. -/
theorem sign_eq_signDigest (skSeed msg rnd : ByteArray) :
    p.sign skSeed msg rnd =
      let salt := Keccak.shake256 (p.messageDigest msg ++ rnd ++ skSeed) p.saltBytes
      p.signDigest skSeed msg salt
        (Keccak.shake256 (p.messageDigest msg ++ salt) p.hashBytes) :=
  rfl

/-- No oracle answers are drawn for the empty second hash function. -/
instance sampleableEmpty (t : PEmpty) : SampleableType ([]ₒ.Range t) := t.elim

/-- The hash functions of the chosen-message game: the outer hash, and no other. -/
abbrev cmaHashSpec : OracleSpec (ByteArray ⊕ PEmpty) := (ByteArray →ₒ p.Digest) + []ₒ

/-- Key generation from a uniform secret seed: the compact public key and the seed. -/
noncomputable def keygen : ProbComp (ByteArray × ByteArray) := do
  let seed ← $ᵗ {b : ByteArray // b.size = p.skSeedBytes}
  pure (p.publicKeyOf seed.val, seed.val)

/-- The public key of `publicKey` is the one of `keygen`. -/
theorem publicKey_eq_map_keygen : p.publicKey = Prod.fst <$> p.keygen := by
  simp [publicKey, keygen]

/-- Salts: `salt_bytes` bytes. -/
abbrev Salt : Type := {b : ByteArray // b.size = p.saltBytes}

/-- A query of the outer hash in the chosen-message game. -/
def digestQuery (x : ByteArray) : OracleComp (unifSpec + p.cmaHashSpec) p.Digest :=
  liftM ((unifSpec + p.cmaHashSpec).query (.inr (.inl x)))

/-- **Signing in the random-oracle model**: a uniform salt, `h` at `SHAKE256(M) ‖ salt`, the
reference's signing on it (empty if all 256 attempts fail). -/
noncomputable def signQ (sk msg : ByteArray) :
    OracleComp (unifSpec + p.cmaHashSpec) ByteArray := do
  let salt ← (liftM ($ᵗ p.Salt : ProbComp p.Salt) : OracleComp (unifSpec + p.cmaHashSpec) p.Salt)
  let h ← p.digestQuery (p.messageDigest msg ++ salt.val)
  pure ((p.signDigest sk msg salt.val h.val).getD ByteArray.empty)

/-- **Verification in the random-oracle model**: against `h` at the message's digest and the
signature's salt. -/
def verifyQ (pk msg sig : ByteArray) : OracleComp (unifSpec + p.cmaHashSpec) Bool := do
  let h ← p.digestQuery (p.hashInput msg sig)
  pure (p.verifyDigest pk sig h.val)

/-- **The scheme in the random-oracle model.** -/
noncomputable def sigAlg :
    SignatureAlg (OracleComp (unifSpec + p.cmaHashSpec)) ByteArray ByteArray ByteArray
      ByteArray where
  keygen := liftM p.keygen
  sign _ sk msg := p.signQ sk msg
  verify := p.verifyQ

/-- Packed signature vectors: `n k` elements, two per byte. -/
abbrev SigVectors : Type := {b : ByteArray // b.size = nibbleBytes (p.n * p.k)}

/-- The bytes of `h` after `t`: the key and counter block of `Λ`. -/
abbrev LamSeed : Type := {b : ByteArray // b.size = 32}

/-- The `h` a signature verifies against, given the seed of `Λ`: `t = P*(s) + L(Λ, s)`, packed,
then the seed (zeros if that has the wrong length). -/
def imageDigest (pk sig lamSeed : ByteArray) : p.Digest :=
  let (n, m, k) := (p.n, p.m, p.k)
  let (p1, p2) := p.expandP1P2 (pk.extract 0 pkSeedBytes)
  let p3 := decode (pk.extract pkSeedBytes pk.size) (triangle p.o * m)
  let lam := decode (Rijndael.ctrXorKeystream .aes128 (slice lamSeed 0 16) (slice lamSeed 16 16)
    (n * m / 2)) (n * m)
  let s := decode sig (k * n)
  let ss := (Array.range k).map fun i => slice s (i * n) n
  let y := encode (p.evalPublicMap p1 p2 p3 lam ss) ++ lamSeed
  if hy : y.size = p.hashBytes then ⟨y, hy⟩ else
    ⟨⟨Array.replicate p.hashBytes 0⟩, by simp [ByteArray.size]⟩

/-- The oracles of the signing simulator: uniform sampling, the outer hash, and programming
it. -/
abbrev simSpec : OracleSpec ((ℕ ⊕ ByteArray ⊕ PEmpty) ⊕ ((_ : ByteArray) × p.Digest)) :=
  SimSpec (ByteArray →ₒ p.Digest) []ₒ

/-- Uniform draws inside the simulator. -/
def simUnif : QueryImpl unifSpec (OracleComp p.simSpec) :=
  ⟨fun n => liftM (p.simSpec.query (.inl (.inl n)))⟩

/-- **The signing simulator**, from the public key alone: a uniform salt, signature vectors and
seed of `Λ`, and `h` at `SHAKE256(M) ‖ salt` programmed to `t ‖ seed` with
`t = P*(s) + L(Λ, s)`. -/
noncomputable def simSign (pk msg : ByteArray) : OracleComp p.simSpec ByteArray := do
  let salt ← simulateQ p.simUnif ($ᵗ p.Salt : ProbComp p.Salt)
  let x ← simulateQ p.simUnif ($ᵗ p.SigVectors : ProbComp p.SigVectors)
  let seed ← simulateQ p.simUnif ($ᵗ LamSeed : ProbComp LamSeed)
  let sig := x.val ++ salt.val
  liftM (p.simSpec.query (.inr ⟨p.messageDigest msg ++ salt.val, p.imageDigest pk sig seed.val⟩))
  pure sig

/-- Verification against the no-message game's oracles. -/
def verifyR (pk msg sig : ByteArray) : OracleComp p.oracles Bool := do
  let h ← (liftM (p.oracles.query (.inr (p.hashInput msg sig))) : OracleComp p.oracles p.Digest)
  pure (p.verifyDigest pk sig h.val)

/-- Verification in the chosen-message game is verification against the outer hash alone,
lifted. -/
theorem verifyQ_eq_simulateQ_verifyR (pk msg sig : ByteArray) :
    p.verifyQ pk msg sig = simulateQ (liftLeft []ₒ) (p.verifyR pk msg sig) := by
  simp [verifyQ, verifyR, digestQuery, liftLeft]

/-- The forgery judge of the chosen-message game is the judge on `verifyR`, lifted. -/
theorem forgeryJudge_verifyQ :
    forgeryJudge p.verifyQ = fun pk a log =>
      simulateQ (liftLeft []ₒ) (forgeryJudge p.verifyR pk a log) := by
  funext pk a log
  simp [forgeryJudge, p.verifyQ_eq_simulateQ_verifyR]

/-- **The signing simulator assumption**, for the forger `main`: the chosen-message experiment
with the scheme's signer is won at most `ε` more often than the game with the programming
simulator `simSign`. This is an assumption, not a proved property: MAYO redraws the vinegar,
not the salt, and no published proof shows that its signatures are close to the
simulator's. -/
def SimulatesSigner
    (main : ByteArray → OracleComp ((unifSpec + p.cmaHashSpec) + (ByteArray →ₒ ByteArray))
      (ByteArray × ByteArray)) (ε : ENNReal) : Prop :=
  𝒟[cmaExperiment p.keygen p.verifyQ (realSigner p.sigAlg.sign) main] {true} ≤
    Pr{let b ← signerGame p.keygen (fun pk _ => progSigner (p.simSign pk)) main
        (forgeryJudge p.verifyQ)}[b = true] + ε

/-- The simulator's uniform draws, run by the forger, leave its state alone. -/
theorem mem_support_run_simUnif {β : Type} (oa : ProbComp β)
    (st : OverlayState (ByteArray →ₒ p.Digest) []ₒ × (ByteArray →ₒ p.Digest).QueryCache)
    {z} (hz : z ∈ support ((simulateQ overlaySimFlat (simulateQ p.simUnif oa)).run st)) :
    z.2 = st := by
  rw [← QueryImpl.simulateQ_compose] at hz
  refine simulateQ_run_preservesInv _ (fun st' => st' = st) ?_ oa st rfl z hz
  intro n st' hst' y hy
  simp only [QueryImpl.compose, simUnif, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map] at hy
  rw [mem_support_overlaySimFlat_unif n st' hy, hst']

/-- **The forger's invariant**: every programmed input is a signed message's digest followed by
a salt. -/
def OverlayInv (O : (ByteArray →ₒ p.Digest).QueryCache)
    (log : QueryLog (ByteArray →ₒ ByteArray)) : Prop :=
  ∀ t, O t ≠ none → ∃ msg ∈ log.map (·.1), ∃ salt : ByteArray,
    salt.size = p.saltBytes ∧ t = p.messageDigest msg ++ salt

/-- **A signing query of the simulator keeps the forger's invariant**: it programs only the
message's digest followed by its salt. -/
theorem overlayInv_of_mem_support_simSign (pk msg : ByteArray)
    (st : OverlayState (ByteArray →ₒ p.Digest) []ₒ)
    (log : QueryLog (ByteArray →ₒ ByteArray))
    (R : (ByteArray →ₒ p.Digest).QueryCache) (hinv : p.OverlayInv st.1 log) {z}
    (hz : z ∈ support ((simulateQ overlaySimFlat (p.simSign pk msg)).run (st, R))) :
    p.OverlayInv z.2.1.1 (log ++ [⟨msg, z.1⟩]) := by
  unfold simSign at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨salt, st₁⟩, h₁, ⟨x, st₂⟩, h₂, ⟨sd, st₃⟩, h₃, ⟨u, st₄⟩, h₄, hz⟩ := hz
  have e₁ := p.mem_support_run_simUnif _ _ h₁
  have e₂ := p.mem_support_run_simUnif _ _ h₂
  have e₃ := p.mem_support_run_simUnif _ _ h₃
  simp only at e₁ e₂ e₃
  subst e₁ e₂ e₃
  have e₄ := mem_support_overlaySimFlat_prog _ _ h₄
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  intro t ht
  simp only at e₄
  rw [e₄] at ht
  by_cases htt : t = p.messageDigest msg ++ salt.val
  · exact ⟨msg, by simp, salt.val, salt.2, htt⟩
  · rw [QueryCache.cacheQuery_of_ne _ _ htt] at ht
    obtain ⟨m, hm, sl, hsl, rfl⟩ := hinv t ht
    exact ⟨m, by simp only [List.map_append, List.mem_append]; exact .inl hm, sl, hsl, rfl⟩

/-- A signature that verifies has the signature's length. -/
theorem size_of_verifyDigest {pk sig h : ByteArray} (hv : p.verifyDigest pk sig h = true) :
    sig.size = p.signatureBytes := by
  unfold verifyDigest at hv
  by_contra hs
  simp [hs] at hv

/-- **The judge against an overlay** asks only the forgery's hash input, and accepts only a
signature of the signature's length on a message never signed. -/
theorem of_mem_support_touchFlat_forgeryJudge (O : (ByteArray →ₒ p.Digest).QueryCache)
    (pk : ByteArray) (a : ByteArray × ByteArray) (log : QueryLog (ByteArray →ₒ ByteArray))
    (R : (ByteArray →ₒ p.Digest).QueryCache) {z}
    (hz : z ∈ support
      ((simulateQ (touchFlat O) (forgeryJudge p.verifyR pk a log)).run (∅, R))) :
    (∀ t, z.2.1 t ≠ none → t = p.hashInput a.1 a.2) ∧
      (z.1 = true → a.1 ∉ log.map (·.1) ∧ a.2.size = p.signatureBytes) := by
  simp only [forgeryJudge, verifyR, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨_, ⟨w, h₁, rfl⟩, rfl⟩ := hz
  obtain ⟨-, -, hne, -⟩ := mem_support_touchFlat_hash O _ _ h₁
  refine ⟨fun t ht => ?_, fun hb => ?_⟩
  · by_contra h
    exact ht (by rw [hne t h]; rfl)
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
    refine ⟨fun hm => ?_, p.size_of_verifyDigest hb.2⟩
    rw [@QueryLog.wasQueried_eq_decide_mem_map_fst _ _ (fun a b => Classical.propDecidable (a = b))]
      at hb
    simp [hm] at hb

/-- **The collision finder of a chosen-message forger**: run the forger with the simulator
against its own overlay, and pair its forgery's message with a signed message of the same
digest (or with itself if there is none). -/
noncomputable def collisionFinder
    (main : ByteArray → OracleComp ((unifSpec + p.cmaHashSpec) + (ByteArray →ₒ ByteArray))
      (ByteArray × ByteArray)) : ProbComp (ByteArray × ByteArray) := do
  let x ← p.keygen
  let y ← (simulateQ (ByteArray →ₒ p.Digest).romImpl
    (overlayForger (p.simSign x.1) (main x.1))).run ∅
  let msg := y.1.1.1
  pure (msg, ((y.1.2.2.map (·.1)).find?
    (fun m => p.messageDigest m == p.messageDigest msg)).getD msg)

/-- **The judge accepts after asking a programmed input only on a digest collision**: it asks
only the forgery's hash input, the message's digest followed by the salt, and accepts only a
message never signed, while every programmed input is a signed message's digest followed by a
salt of the same length; the collision finder then outputs the two messages. -/
theorem prEvent_overlayJudged_bad_le
    (main : ByteArray → OracleComp ((unifSpec + p.cmaHashSpec) + (ByteArray →ₒ ByteArray))
      (ByteArray × ByteArray)) :
    Pr{let z ← p.keygen >>= fun x => (simulateQ (ByteArray →ₒ p.Digest).romImpl
        (overlayJudged (p.simSign x.1) (main x.1) (forgeryJudge p.verifyR x.1))).run ∅}[
        z.1.1.1 = true ∧ ∃ t, z.1.1.2 t ≠ none ∧ z.1.2.1.1 t ≠ none] ≤
      crAdvantage p.messageDigest (p.collisionFinder main) := by
  -- Key by key and forger run by run: if the judge accepts after asking a programmed input,
  -- the forgery's message and a signed message have one digest, so the finder's pair collides.
  unfold crAdvantage crExperiment collisionFinder
  rw [← prEvent_eq_evalDist_singleton]
  simp only [bind_assoc, pure_bind]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun x => ?_
  rw [run_overlayJudged]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun y hy => ?_
  have hinv : p.OverlayInv y.1.2.1.1 y.1.2.2 :=
    inv_of_mem_support_overlayForger (p.simSign x.1) (main x.1)
      (fun O log _ => p.OverlayInv O log) (fun t h => by simp at h) (fun _ _ _ _ h _ => h)
      (fun msg s log R _ hI hz => p.overlayInv_of_mem_support_simSign x.1 msg s log R hI hz) hy
  rw [prEvent_map]
  set msg := y.1.1.1
  set found := (List.find? (fun m => p.messageDigest m == p.messageDigest msg)
    (List.map (fun x => x.fst) y.1.2.2))
  by_cases hc : msg ≠ found.getD msg ∧ p.messageDigest msg = p.messageDigest (found.getD msg)
  · simp only [hc, ne_eq, not_false_eq_true, and_self, decide_true, prEvent_pure]
    rw [ite_eq_left trivial]
    exact prEvent_le_one _
  refine (prEvent_mono_of_support _ _ (fun _ => False) fun z hz hbad => ?_).trans (by simp)
  obtain ⟨hb, t, hT, hO⟩ := hbad
  obtain ⟨honly, hacc⟩ := p.of_mem_support_touchFlat_forgeryJudge _ _ _ _ _ hz
  obtain ⟨hnq, hsize⟩ := hacc hb
  obtain ⟨m, hm, sl, hsl, ht⟩ := hinv t hO
  rw [honly t hT] at ht
  change p.messageDigest msg ++ slice y.1.1.2 (nibbleBytes (p.n * p.k)) p.saltBytes =
    p.messageDigest m ++ sl at ht
  have hslice : (slice y.1.1.2 (nibbleBytes (p.n * p.k)) p.saltBytes).size = p.saltBytes := by
    simp [slice, ByteArray.size_extract, hsize, signatureBytes]
  have hd := (append_inj_of_size_eq_right ht (by rw [hslice, hsl])).1
  obtain ⟨m', hm'⟩ : ∃ m', found = some m' := by
    refine Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨m, hm, ?_⟩)
    simp [hd]
  have hm'mem := List.mem_of_find?_eq_some hm'
  have hm'eq := List.find?_some hm'
  simp only [beq_iff_eq] at hm'eq
  rw [hm', Option.getD_some] at hc
  exact hc ⟨fun h => hnq (by change msg ∈ _; rw [h]; exact hm'mem), hm'eq.symm⟩

/-- **The no-message forger of a chosen-message forger**: the forger with the simulator run
against its own overlay of programmed hash values. -/
noncomputable def overlayNmaForger
    (main : ByteArray → OracleComp ((unifSpec + p.cmaHashSpec) + (ByteArray →ₒ ByteArray))
      (ByteArray × ByteArray)) (pk : ByteArray) : OracleComp p.oracles (ByteArray × ByteArray) :=
  (·.1) <$> overlayForger (p.simSign pk) (main pk)

/-- **The simulator's game, reduced to EUF-NMA.** With the programming simulator as signer, the
forgery judge accepts at most as often as the no-message forger `overlayNmaForger` forges, plus
the advantage of the digest collision finder `collisionFinder`. -/
theorem signerGame_simSign_le
    (main : ByteArray → OracleComp ((unifSpec + p.cmaHashSpec) + (ByteArray →ₒ ByteArray))
      (ByteArray × ByteArray)) :
    Pr{let b ← signerGame p.keygen (fun pk _ => progSigner (p.simSign pk)) main
        (forgeryJudge p.verifyQ)}[b = true] ≤
      Pr{let b ← p.nmaExperiment (p.overlayNmaForger main)}[b = true] +
        crAdvantage p.messageDigest (p.collisionFinder main) := by
  -- The overlay hop; its bad event is a digest collision; the judge accepts only when the
  -- verifier does.
  rw [p.forgeryJudge_verifyQ]
  refine (signerGame_progSigner_le p.keygen p.simSign main (forgeryJudge p.verifyR)).trans ?_
  refine add_le_add ?_ (p.prEvent_overlayJudged_bad_le main)
  unfold nmaExperiment
  rw [publicKey_eq_map_keygen, bind_map_left]
  apply prEvent_bind_mono_of_forall_le
  intro x
  obtain ⟨pk, sk⟩ := x
  dsimp only
  set A := overlayForger (p.simSign pk) (main pk)
  have hL : (A >>= fun w => forgeryJudge p.verifyR pk w.1 w.2.2) =
      (fun z => (!(@QueryLog.wasQueried _ _ (fun a b => Classical.propDecidable (a = b))
          z.1.2.2 z.1.1.1) && z.2)) <$>
        (A >>= fun w => (fun v => (w, v)) <$> p.verifyR pk w.1.1 w.1.2) := by
    simp [forgeryJudge, map_bind]
  have hR : (do
      let z ← p.overlayNmaForger main pk
      let d ← (liftM (p.oracles.query (.inr (p.hashInput z.1 z.2))) :
        OracleComp p.oracles p.Digest)
      pure (p.verifyDigest pk z.2 d.val)) =
      Prod.snd <$> (A >>= fun w => (fun v => (w, v)) <$> p.verifyR pk w.1.1 w.1.2) := by
    simp [overlayNmaForger, A, verifyR, map_bind]
  rw [hL, hR, simulateQ_map, simulateQ_map, StateT.run'_eq, StateT.run'_eq, StateT.run_map,
    StateT.run_map, Functor.map_map, Functor.map_map, prEvent_map, prEvent_map]
  refine prEvent_mono _ _ _ fun z hz => ?_
  simp only [Bool.and_eq_true] at hz ⊢
  exact hz.2

/-- The simulator's uniform draws ask no hash value. -/
theorem isQueryBoundP_simUnif {β : Type} (oa : ProbComp β) :
    IsQueryBoundP (simulateQ p.simUnif oa) (fun t => simGraphQuery (fun _ => true) t = true) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind n k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map]
    exact (isQueryBoundP_query_bind_iff _ (.inl (.inl n)) _ _).2
      ⟨.inl (by simp [simGraphQuery, hashGraphQuery]), fun u => (ih u).mono (by split <;> simp)⟩

/-- **The simulator asks no hash value**: it only draws and programs. -/
theorem isQueryBoundP_simSign (pk msg : ByteArray) :
    IsQueryBoundP (p.simSign pk msg) (fun t => simGraphQuery (fun _ => true) t = true) 0 := by
  unfold simSign
  refine isQueryBoundP_bind_le (n := 0) (m := 0) (p.isQueryBoundP_simUnif _) (fun _ _ =>
    isQueryBoundP_bind_le (n := 0) (m := 0) (p.isQueryBoundP_simUnif _) (fun _ _ =>
      isQueryBoundP_bind_le (n := 0) (m := 0) (p.isQueryBoundP_simUnif _) (fun _ _ =>
        isQueryBoundP_bind_le (n := 0) (m := 0)
          ((isQueryBoundP_query_iff _ _ _).2 fun h => by simp [simGraphQuery] at h)
          (fun _ _ => by simp)
          le_rfl) le_rfl) le_rfl) le_rfl

/-- The no-message forger asks at most `qH` hash values: the adversary's own. -/
theorem isQueryBoundP_overlayNmaForger
    (main : ByteArray → OracleComp ((unifSpec + p.cmaHashSpec) + (ByteArray →ₒ ByteArray))
      (ByteArray × ByteArray)) {qS qH : ℕ}
    (hS : ∀ pk, (main pk).IsQueryBoundP
      (fun t => cmaSignQuery p.cmaHashSpec ByteArray ByteArray t = true) qS)
    (hH : ∀ pk, (main pk).IsQueryBoundP
      (fun t => cmaHashQuery p.cmaHashSpec ByteArray ByteArray t = true) qH) (pk : ByteArray) :
    (p.overlayNmaForger main pk).IsQueryBoundP (fun t => t.isRight = true) qH := by
  have h := isQueryBoundP_overlayForger (fun _ => true) (p.simSign pk) (main pk) (hH pk) (hS pk)
    (p.isQueryBoundP_simSign pk)
  unfold overlayNmaForger
  rw [map_eq_bind_pure_comp]
  refine (isQueryBoundP_bind (h.of_imp fun t ht => ?_) fun _ _ => isQueryBoundP_pure _ _ 0).mono
    (by simp)
  rcases t with n | t
  · simp at ht
  · rfl

/-- **EUF-CMA of MAYO in the random-oracle model, under the signing simulator assumption.**
For a forger making at most `qS` signing and `qH` hash queries, whose game the programming
simulator matches up to `ε` (`SimulatesSigner`), the chosen-message advantage is at most
`qH + 1` times the probability that the named solver inverts the public map at a uniform `h`,
plus the probability that the named finder outputs a collision of the message digest, plus
`ε`. -/
theorem unforgeableAdvantage_le (adv : SignatureAlg.UnforgeableAdversary p.sigAlg) {qS qH : ℕ}
    {ε : ENNReal}
    (hS : ∀ pk, (adv.main pk).IsQueryBoundP
      (fun t => cmaSignQuery p.cmaHashSpec ByteArray ByteArray t = true) qS)
    (hH : ∀ pk, (adv.main pk).IsQueryBoundP
      (fun t => cmaHashQuery p.cmaHashSpec ByteArray ByteArray t = true) qH)
    (hsim : p.SimulatesSigner adv.main ε) :
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom p.cmaHashSpec) adv ≤
      (qH + 1) * Pr{let b ← p.inversionExperiment (p.embedSolver qH
          (p.overlayNmaForger adv.main))}[b = true] +
        crAdvantage p.messageDigest (p.collisionFinder adv.main) + ε := by
  -- The assumption swaps the signer for the simulator; the simulator's game is the no-message
  -- game of the overlay forger plus the collision term; the no-message bound gives the
  -- inversion.
  rw [unforgeableAdvantage_eq_cmaExperiment p.sigAlg p.keygen rfl adv]
  refine hsim.trans (add_le_add ((p.signerGame_simSign_le adv.main).trans ?_) le_rfl)
  exact add_le_add (p.prEvent_nmaExperiment_le qH _
    (p.isQueryBoundP_overlayNmaForger adv.main hS hH)) le_rfl

end ParamSet

end MAYO
