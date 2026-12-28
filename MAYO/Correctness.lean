/-
  assay-mayo - MAYO signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import MAYO.SignModel
public import MAYO.KeyGenModel

/-!
# Correctness

Honest signatures verify (`ParamSet.verify_sign`, and `verify_sign_of_mem` for the four
parameter sets). The signer accepts a solution `x` only if `A x = y`, so the signature points
`sᵢ = (vᵢ + O xᵢ, xᵢ)` satisfy `P*(s) + L(Λ, s) = t`
(`ParamSet.whippedEval_signature_eq_of_dot_eq`). The verifier reads them back from the
encoding (`decode` of `encode` keeps every element, `val_decode_encode`), reads `seed_pk` and
`P₃` back from the public key, so its public map is the public system of `O`, `P₁`, `P₂`
(`ParamSet.pMat_publicKey`), recovers the salt and so `t` and `Λ`, and computes
`P*(s) + L(Λ, s)` (`ParamSet.mvec_evalPublicMap`) with reduced entries, equal to `t` as bytes.
-/

@[expose] public section

namespace MAYO

open VCVio.Algorithms Assay Assay.Kat.Bytes Assay.Multivariate Matrix

/-- The packing identities on nibbles, checked on all `16 × 16` pairs. -/
theorem nibble_fin : ∀ i j : Fin 16,
    ((i.val.toUInt8 ||| (j.val.toUInt8 <<< 4)) &&& 15 = i.val.toUInt8) ∧
    ((i.val.toUInt8 ||| (j.val.toUInt8 <<< 4)) >>> 4 = j.val.toUInt8) := by decide

/-- A byte's low nibble, as a number below `16`. -/
theorem and_15_eq_toUInt8 (a : UInt8) :
    a &&& (15 : UInt8) = (⟨(a &&& 15).toNat, toNat_and_15_lt a⟩ : Fin 16).val.toUInt8 := by
  simp

/-- The low nibble of a packed byte. -/
theorem pack_and_15 (a b : UInt8) :
    ((a &&& (15 : UInt8)) ||| ((b &&& (15 : UInt8)) <<< 4)) &&& (15 : UInt8) = a &&& 15 := by
  rw [and_15_eq_toUInt8 a, and_15_eq_toUInt8 b]; exact (nibble_fin _ _).1

/-- The high nibble of a packed byte. -/
theorem pack_shiftRight_4 (a b : UInt8) :
    ((a &&& (15 : UInt8)) ||| ((b &&& (15 : UInt8)) <<< 4)) >>> 4 = b &&& 15 := by
  rw [and_15_eq_toUInt8 a, and_15_eq_toUInt8 b]; exact (nibble_fin _ _).2

/-- `decode b n` has `n` elements. -/
@[simp] theorem size_decode (b : ByteArray) (n : Nat) : (decode b n).size = n := by
  unfold decode; simp only [ByteArray.size, Array.size_ofFn]

/-- `encode` packs two elements per byte. -/
@[simp] theorem size_encode (e : ByteArray) : (encode e).size = (e.size + 1) / 2 := by
  unfold encode; simp only [ByteArray.size, Array.size_ofFn]

/-- Element `j` of a decoding: the low nibble of byte `j / 2` for even `j`, else its high
nibble. -/
theorem getElem!_decode (b : ByteArray) {n j : Nat} (hj : j < n) : (decode b n)[j]! =
    if j % 2 = 0 then b[j / 2]! &&& 0xf else b[j / 2]! >>> 4 := by
  rw [getElem!_pos (decode b n) j (by simpa using hj)]
  unfold decode
  erw [Array.getElem_ofFn]

/-- Decoded elements are reduced. -/
theorem reduced_decode (b : ByteArray) (n j : Nat) : Reduced (decode b n)[j]! := by
  by_cases hj : j < n
  · rw [getElem!_decode b hj]
    split
    · exact reduced_and_15 _
    · unfold Reduced; rw [UInt8.toNat_shiftRight]; have := UInt8.toNat_lt (b[j / 2]!); simp; omega
  · rw [getElem!_neg (decode b n) j (by simpa using hj)]; exact reduced_zero

/-- Decoding an encoding gives back the elements' values. -/
theorem val_decode_encode (e : ByteArray) {n j : Nat} (hj : j < n) (he : j < e.size) :
    val (decode (encode e) n)[j]! = val e[j]! := by
  rw [getElem!_decode _ hj]
  have hlt : j / 2 < (encode e).size := by simp; omega
  rw [getElem!_pos (encode e) (j / 2) hlt]
  simp only [encode]
  split
  · rename_i h
    have : 2 * (j / 2) = j := by omega
    erw [Array.getElem_ofFn]
    simp only [this]
    rw [pack_and_15, val_and_15]
  · rename_i h
    have h1 : 2 * (j / 2) + 1 = j := by omega
    erw [Array.getElem_ofFn]
    simp only [h1]
    rw [getElem?_pos e j he, Option.getD_some, pack_shiftRight_4, val_and_15,
      getElem!_pos e j he]

/-- Decoding reads only the bytes it needs: a suffix past them does not matter. -/
theorem decode_append (a b : ByteArray) {n : Nat} (hn : (n + 1) / 2 ≤ a.size) :
    decode (a ++ b) n = decode a n := by
  unfold decode
  congr 2
  funext j
  have hj : j.val / 2 < a.size := by have := j.isLt; omega
  rw [getElem!_append_of_lt hj]

namespace ParamSet
variable (p : ParamSet)

/-- The signature vectors have `k n` elements. -/
@[simp] theorem size_signatureVectors (e : Expanded) (vs : Array ByteArray) (x : ByteArray) :
    (p.signatureVectors e vs x).size = p.k * p.n := by
  unfold signatureVectors; simp only [ByteArray.size, Array.size_ofFn]

/-- Element `a` of signature vector `i`. -/
theorem getElem!_signatureVectors (e : Expanded) (vs : Array ByteArray) (x : ByteArray)
    {i a : Nat} (hi : i < p.k) (ha : a < p.n) :
    (p.signatureVectors e vs x)[i * p.n + a]! = if a < p.v then
      (List.range p.o).foldl (fun acc c => acc ^^^ gmul e.o[a * p.o + c]! x[i * p.o + c]!)
        (vs[i]!)[a]!
    else x[i * p.o + (a - p.v)]! := by
  have hlt : i * p.n + a < p.k * p.n := by
    calc i * p.n + a < i * p.n + p.n := by omega
      _ = (i + 1) * p.n := by ring
      _ ≤ p.k * p.n := Nat.mul_le_mul_right _ hi
  rw [getElem!_pos (p.signatureVectors e vs x) _ (by simpa using hlt)]
  unfold signatureVectors
  erw [Array.getElem_ofFn]
  have h1 : (i * p.n + a) / p.n = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]
  have h2 : (i * p.n + a) % p.n = a := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  simp only [h1, h2]

/-- The vinegar part of a signature vector: `vᵢ + O xᵢ`. -/
theorem val_signatureVectors_vinegar (hon : p.o ≤ p.n) (e : Expanded) (vs : Array ByteArray)
    (x : ByteArray) {i : Nat} (hi : i < p.k) (a : Fin p.v) :
    val (p.signatureVectors e vs x)[i * p.n + a.val]! =
      vecOf vs[i]! 0 p.v a + (p.oMat e.o *ᵥ vecOf x (i * p.o) p.o) a := by
  have hv : p.v + p.o = p.n := by unfold v; omega
  rw [getElem!_signatureVectors p e vs x hi (by omega)]
  simp only [a.isLt, ↓reduceIte, val_foldl_xor, Function.comp_def, val_gmul, vecOf,
    Nat.zero_add, mulVec, dotProduct, oMat]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun c => val e.o[a.val * p.o + c]! * val x[i * p.o + c]!),
    Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe,
    Multiset.sum_coe]

/-- The oil part of a signature vector: `xᵢ`. -/
theorem val_signatureVectors_oil (hon : p.o ≤ p.n) (e : Expanded) (vs : Array ByteArray)
    (x : ByteArray) {i : Nat} (hi : i < p.k) (c : Fin p.o) :
    val (p.signatureVectors e vs x)[i * p.n + (p.v + c.val)]! = vecOf x (i * p.o) p.o c := by
  have hv : p.v + p.o = p.n := by unfold v; omega
  rw [getElem!_signatureVectors p e vs x hi (by omega)]
  simp only [show ¬ p.v + c.val < p.v by omega, ↓reduceIte, Nat.add_sub_cancel_left, vecOf]

/-- The verifier's signature vectors are the signer's signature points `(vᵢ + O xᵢ, xᵢ)`. -/
theorem sumVec_signatureVectors (hon : p.o ≤ p.n) (e : Expanded) (vs : Array ByteArray)
    (x salt : ByteArray) {i : Nat} (hi : i < p.k) :
    p.sumVec (slice (decode (encode (p.signatureVectors e vs x) ++ salt) (p.k * p.n))
        (i * p.n) p.n) 0 =
      signature (p.oMat e.o) (vecOf vs[i]! 0 p.v) (vecOf x (i * p.o) p.o) := by
  have hv : p.v + p.o = p.n := by unfold v; omega
  have hlt : ∀ a, a < p.n → i * p.n + a < p.k * p.n := fun a ha => by
    calc i * p.n + a < i * p.n + p.n := by omega
      _ = (i + 1) * p.n := by ring
      _ ≤ p.k * p.n := Nat.mul_le_mul_right _ hi
  have hent : ∀ a, a < p.n → val (slice (decode (encode (p.signatureVectors e vs x) ++ salt)
      (p.k * p.n)) (i * p.n) p.n)[a]! = val (p.signatureVectors e vs x)[i * p.n + a]! := by
    intro a ha
    rw [slice, getElem!_extract, ite_eq_left (by omega),
      decode_append _ _ (by simp), val_decode_encode _ (hlt a ha) (by simpa using hlt a ha)]
  funext c
  cases c with
  | inl a =>
    show val _ = vecOf vs[i]! 0 p.v a + (p.oMat e.o *ᵥ vecOf x (i * p.o) p.o) a
    rw [Nat.zero_add, hent a.val (by omega), val_signatureVectors_vinegar p hon e vs x hi a]
  | inr c =>
    show val _ = 0 + vecOf x (i * p.o) p.o c
    rw [Nat.zero_add, zero_add, hent (p.v + c.val) (by omega),
      val_signatureVectors_oil p hon e vs x hi c]

/-- `evalPublicMap` has `m` entries, all reduced. -/
theorem keepsReduced_evalPublicMap (p1 p2 p3 lam : ByteArray) (ss : Array ByteArray) :
    (p.evalPublicMap p1 p2 p3 lam ss).size = p.m ∧
      ∀ j : Nat, Reduced (p.evalPublicMap p1 p2 p3 lam ss)[j]! := by
  have hu : ∀ (i j : Nat) (u : ByteArray), (∀ j, Reduced u[j]!) →
      KeepsReduced (fun acc => addInto acc 0 (p.mulE i j u) 0 p.m) p.m :=
    fun i j u hu => KeepsReduced.addInto _ _ (by omega)
      fun _ _ => p.reduced_mulZPow _ _ hu _
  rw [evalPublicMap_eq_foldl]
  refine (KeepsReduced.foldl (N := p.m) (List.range' 0 p.k) fun i _ =>
    (hu i 0 _ (p.reduced_dot _ _ _)).comp (KeepsReduced.foldl _ fun j _ => hu i j _ (by
      intro j'
      split
      · exact p.reduced_dot _ _ _ _
      · exact reduced_addInto _ _ _ _ _ (by simp) j' (p.reduced_dot _ _ _ _)
          fun _ _ => p.reduced_dot _ _ _ _))) _ (size_zeros _) (reduced_replicate_zero _)

/-- The public seed has `16` bytes. -/
theorem size_pkSeed (skSeed : ByteArray) : (p.expand skSeed).pkSeed.size = pkSeedBytes := by
  simp only [expand, ByteArray.size_extract, Keccak.shake256_size]
  omega

/-- `P₁`, `P₂` expanded from the public seed are the signer's. -/
theorem expandP1P2_pkSeed (skSeed : ByteArray) :
    p.expandP1P2 (p.expand skSeed).pkSeed = ((p.expand skSeed).p1, (p.expand skSeed).p2) := rfl

/-- `P₃` has `triangle o · m` elements. -/
theorem size_p3 (e : Expanded) (t : ByteArray) : (p.p3 e t).size = triangle p.o * p.m := by
  rw [p3_eq_foldl, size_foldl_of_size _ (fun a acc => size_foldl_of_size _ (fun b acc => by
    unfold p3Step; split <;> simp) _ acc), size_zeros]

/-- The expanded `P₂` has `(n - o) o m` elements (for even `m`). -/
theorem size_p2 (hm : p.m % 2 = 0) (skSeed : ByteArray) :
    (p.expand skSeed).p2.size = p.v * p.o * p.m := by
  simp only [expand, expandP1P2, size_decode, p2Bytes]
  have : p.m * (p.v * p.o) % 2 = 0 := by rw [Nat.mul_mod, hm, zero_mul, Nat.zero_mod]
  rw [Nat.mul_comm (p.v * p.o)]
  omega

/-- The public map read from the compact public key is the public system of `O`, `P₁`, `P₂`. -/
theorem pMat_publicKey (hm : p.m % 2 = 0) (skSeed : ByteArray) :
    (fun k => p.pMat (p.expand skSeed).p1 (p.expand skSeed).p2
      (decode (encode (p.p3 (p.expand skSeed) (p.p1OPlusP2 (p.expand skSeed))))
        (triangle p.o * p.m)) k) =
      publicSystem (p.oMat (p.expand skSeed).o) (p.p1Mat (p.expand skSeed).p1)
        (p.p2Mat (p.expand skSeed).p2) := by
  funext k
  rw [pMat, publicSystem, ← p3Mat_p3 p _ (p.size_p2 hm skSeed) k]
  congr 1
  funext a b
  simp only [p3Mat]
  split
  · rename_i hab
    have hlt := block_end_le (m := p.m) (triIndex_lt_triangle hab b.isLt)
    have := k.isLt
    rw [val_decode_encode _ (by omega) (by rw [size_p3]; omega)]
  · rfl

/-- The public key has `publicKeyBytes` bytes (for even `m`). -/
theorem size_publicKeyOf (hm : p.m % 2 = 0) (skSeed : ByteArray) :
    (p.publicKeyOf skSeed).size = p.publicKeyBytes := by
  simp only [publicKeyOf, ByteArray.size_append, size_pkSeed, size_encode, size_p3,
    publicKeyBytes, p3Bytes]
  have : triangle p.o * p.m % 2 = 0 := by rw [Nat.mul_mod, hm, mul_zero, Nat.zero_mod]
  rw [Nat.mul_comm p.m]
  omega

/-- The public key starts with the public seed. -/
theorem publicKeyOf_prefix (skSeed : ByteArray) :
    (p.publicKeyOf skSeed).extract 0 pkSeedBytes = (p.expand skSeed).pkSeed :=
  extract_prefix_of_size _ _ (p.size_pkSeed skSeed)

/-- After the public seed, the public key is the encoding of `P₃`. -/
theorem publicKeyOf_suffix (skSeed : ByteArray) :
    (p.publicKeyOf skSeed).extract pkSeedBytes (p.publicKeyOf skSeed).size =
      encode (p.p3 (p.expand skSeed) (p.p1OPlusP2 (p.expand skSeed))) := by
  rw [← p.size_pkSeed skSeed]
  exact extract_append_size_size _ _

/-- The verifier accepts the encoded signature vectors of a solution `x` of the signer's
linear system `A x = y`, followed by the salt. -/
theorem verify_of_solution (hon : p.o ≤ p.n) (hk : 0 < p.k) (hm : p.m % 2 = 0)
    (skSeed msg salt : ByteArray) (hsalt : salt.size = p.saltBytes) (vs : Array ByteArray)
    (hvs : vs.size = p.k) (x : ByteArray)
    (hdot : p.dot x (p.linearSystem (p.expand skSeed) (p.lMat (p.expand skSeed))
        (decode (Rijndael.ctrXorKeystream .aes128
          (slice (Keccak.shake256 (Keccak.shake256 msg p.digestBytes ++ salt) (p.mBytes + 32))
            p.mBytes 16)
          (slice (Keccak.shake256 (Keccak.shake256 msg p.digestBytes ++ salt) (p.mBytes + 32))
            (p.mBytes + 16) 16) (p.n * p.m / 2)) (p.n * p.m))
        (decode (Keccak.shake256 (Keccak.shake256 msg p.digestBytes ++ salt) (p.mBytes + 32))
          p.m) vs).1 (p.k * p.o) =
      (p.linearSystem (p.expand skSeed) (p.lMat (p.expand skSeed))
        (decode (Rijndael.ctrXorKeystream .aes128
          (slice (Keccak.shake256 (Keccak.shake256 msg p.digestBytes ++ salt) (p.mBytes + 32))
            p.mBytes 16)
          (slice (Keccak.shake256 (Keccak.shake256 msg p.digestBytes ++ salt) (p.mBytes + 32))
            (p.mBytes + 16) 16) (p.n * p.m / 2)) (p.n * p.m))
        (decode (Keccak.shake256 (Keccak.shake256 msg p.digestBytes ++ salt) (p.mBytes + 32))
          p.m) vs).2) :
    p.verify (p.publicKeyOf skSeed) msg
      (encode (p.signatureVectors (p.expand skSeed) vs x) ++ salt) = true := by
  have hsv : (encode (p.signatureVectors (p.expand skSeed) vs x)).size =
      nibbleBytes (p.n * p.k) := by
    rw [size_encode, size_signatureVectors, nibbleBytes, Nat.mul_comm]
  have hsig : (encode (p.signatureVectors (p.expand skSeed) vs x) ++ salt).size =
      p.signatureBytes := by
    rw [ByteArray.size_append, hsv, hsalt, signatureBytes]
  have hsl : slice (encode (p.signatureVectors (p.expand skSeed) vs x) ++ salt)
      (nibbleBytes (p.n * p.k)) p.saltBytes = salt := by
    have := extract_append_size_size (encode (p.signatureVectors (p.expand skSeed) vs x)) salt
    rw [ByteArray.size_append, hsv, hsalt] at this
    exact this
  unfold verify
  rw [size_publicKeyOf p hm, hsig]
  simp only [bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [hsl, publicKeyOf_prefix, expandP1P2_pkSeed, ← size_publicKeyOf p hm, publicKeyOf_suffix]
  generalize hlam : decode (Rijndael.ctrXorKeystream .aes128
    (slice (Keccak.shake256 (Keccak.shake256 msg p.digestBytes ++ salt) (p.mBytes + 32))
      p.mBytes 16)
    (slice (Keccak.shake256 (Keccak.shake256 msg p.digestBytes ++ salt) (p.mBytes + 32))
      (p.mBytes + 16) 16) (p.n * p.m / 2)) (p.n * p.m) = lam at hdot ⊢
  generalize hh : Keccak.shake256 (Keccak.shake256 msg p.digestBytes ++ salt) (p.mBytes + 32) = h
    at hdot ⊢
  set e := p.expand skSeed
  set ss := (Array.range p.k).map fun i =>
    slice (decode (encode (p.signatureVectors e vs x) ++ salt) (p.k * p.n)) (i * p.n) p.n
  have hss : ss.size = p.k := by simp [ss]
  have hmv : p.mvec (p.evalPublicMap e.p1 e.p2
      (decode (encode (p.p3 e (p.p1OPlusP2 e))) (triangle p.o * p.m)) lam ss) 0 =
      p.mvec (decode h p.m) 0 := by
    rw [mvec_evalPublicMap p hon hk _ _ _ _ ss hss, pMat_publicKey p hm skSeed]
    have hsv : ∀ i : Fin p.k, p.sumVec ss[i.val]! 0 =
        signature (p.oMat e.o) (vecOf vs[i.val]! 0 p.v) (vecOf x (i.val * p.o) p.o) := by
      intro i
      rw [getElem!_map_range_eq]; simp only [i.isLt, ↓reduceIte]
      exact p.sumVec_signatureVectors hon e vs x salt i.isLt
    simp only [hsv]
    exact p.whippedEval_signature_eq_of_dot_eq e (p.size_p2 hm skSeed) hk lam _
      (size_decode _ _) vs hvs x hdot
  obtain ⟨hs1, hr1⟩ := p.keepsReduced_evalPublicMap e.p1 e.p2
    (decode (encode (p.p3 e (p.p1OPlusP2 e))) (triangle p.o * p.m)) lam ss
  rw [beq_iff_eq]
  apply ByteArray.ext
  apply Array.ext (by rw [← ByteArray.size, ← ByteArray.size, hs1, size_decode])
  intro j hj1 hj2
  have hj : j < p.m := by rw [← hs1]; exact hj1
  have := congrFun hmv ⟨j, hj⟩
  simp only [mvec, Nat.zero_add] at this
  have heq := eq_of_val_eq (hr1 j) (reduced_decode _ _ _) this
  rwa [getElem!_pos _ j hj1, getElem!_pos _ j hj2] at heq

/-- **Honest signatures verify**: a signature that `sign` returns verifies under the public
key of the same secret seed. -/
theorem verify_sign (hon : p.o ≤ p.n) (hk : 0 < p.k) (hm : p.m % 2 = 0)
    (skSeed msg rnd sig : ByteArray) (h : p.sign skSeed msg rnd = some sig) :
    p.verify (p.publicKeyOf skSeed) msg sig = true := by
  unfold sign at h
  obtain ⟨ctr, -, hctr⟩ := List.exists_of_findSome?_eq_some h
  simp only [signAttempt] at hctr
  split at hctr
  · exact absurd hctr (by simp)
  rename_i x _
  split at hctr
  swap
  · exact absurd hctr (by simp)
  rename_i hdot
  cases hctr
  exact p.verify_of_solution hon hk hm skSeed msg _ (by simp) _ (by simp) x (beq_iff_eq.mp hdot)

end ParamSet

/-- **Honest signatures verify**, for each of the four parameter sets. -/
theorem verify_sign_of_mem {p : ParamSet} (hp : p ∈ allParamSets)
    (skSeed msg rnd sig : ByteArray) (h : p.sign skSeed msg rnd = some sig) :
    p.verify (p.publicKeyOf skSeed) msg sig = true := by
  have hc : p.o ≤ p.n ∧ 0 < p.k ∧ p.m % 2 = 0 := by
    simp only [allParamSets, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  exact p.verify_sign hc.1 hc.2.1 hc.2.2 skSeed msg rnd sig h

end MAYO
