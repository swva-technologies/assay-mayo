/-
  assay-mayo - MAYO signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import MAYO.Verify
public import MAYO.Model

/-!
# Verification as the whipped map (proofs)

A vector of `n = (n - o) + o` elements is a vector on `Fin (n - o) ⊕ Fin o` (`sumVec`), and the
key's blocks make the matrices `[[P₁ₖ, P₂ₖ], [0, P₃ₖ]]` (`pMat`). `pTimes` computes
`Pₖ x` (`mvec_pTimes_inl`, `mvec_pTimes_inr`), and `evalPublicMap` computes Assay's whipped map
plus the linear term, `P*(s) + Σᵢ E_{i0} Λ sᵢ` (`mvec_evalPublicMap`).
-/

@[expose] public section

namespace MAYO

open Assay Assay.Kat.Bytes Assay.Multivariate Matrix

namespace ParamSet

variable (p : ParamSet)

/-- A vector of `n` elements of `x` from offset `off`, on `Fin (n - o) ⊕ Fin o`. -/
noncomputable def sumVec (x : ByteArray) (off : Nat) : Fin p.v ⊕ Fin p.o → K :=
  Sum.elim (vecOf x off p.v) (vecOf x (off + p.v) p.o)

/-- Coordinate `k` of the public map's matrix `[[P₁ₖ, P₂ₖ], [0, P₃ₖ]]`. -/
noncomputable def pMat (p1 p2 p3 : ByteArray) (k : Fin p.m) :
    Matrix (Fin p.v ⊕ Fin p.o) (Fin p.v ⊕ Fin p.o) K :=
  fromBlocks (p.p1Mat p1 k) (p.p2Mat p2 k) 0 (p.p3Mat p3 k)

/-- `Λ`, the `m × n` matrix stored column by column (column `c` at `c m`), with its columns on
`Fin (n - o) ⊕ Fin o`. -/
noncomputable def lamMat (lam : ByteArray) : Matrix (Fin p.m) (Fin p.v ⊕ Fin p.o) K :=
  fun k c => Sum.elim (fun a : Fin p.v => val lam[a.val * p.m + k]!)
    (fun b : Fin p.o => val lam[(p.v + b.val) * p.m + k]!) c

/-- `dot` over `n = (n - o) + o` elements, split into the vinegar and oil parts. -/
theorem mvec_dot_split (hon : p.o ≤ p.n) (x w : ByteArray) :
    p.mvec (p.dot x w p.n) 0 = (∑ r : Fin p.v, val x[r.val]! • p.mvec w (r.val * p.m)) +
      ∑ a : Fin p.o, val x[p.v + a.val]! • p.mvec w ((p.v + a.val) * p.m) := by
  have hn : p.n = p.v + p.o := by unfold v; omega
  rw [mvec_dot, Fin.sum_univ_eq_sum_range (fun r => val x[r]! • p.mvec w (r * p.m)), hn,
    Finset.sum_range_add, ← Fin.sum_univ_eq_sum_range (fun r => val x[r]! • p.mvec w (r * p.m)),
    ← Fin.sum_univ_eq_sum_range (fun a => val x[p.v + a]! • p.mvec w ((p.v + a) * p.m))]

/-- `pTimes` as nested folds. -/
theorem pTimes_eq_foldl (p1 p2 p3 x : ByteArray) : p.pTimes p1 p2 p3 x =
    (List.range' 0 p.o).foldl (fun acc a => (List.range' a (p.o - a)).foldl (fun acc b =>
      axpy acc ((p.v + a) * p.m) x[p.v + b]! p3 (triIndex p.o a b * p.m) p.m) acc)
    ((List.range' 0 p.v).foldl (fun acc r => (List.range' 0 p.o).foldl (fun acc c =>
      axpy acc (r * p.m) x[p.v + c]! p2 ((r * p.o + c) * p.m) p.m)
      ((List.range' r (p.v - r)).foldl (fun acc c =>
        axpy acc (r * p.m) x[c]! p1 (triIndex p.v r c * p.m) p.m) acc))
      (ByteArray.mk (Array.replicate (p.n * p.m) 0))) := by
  simp [pTimes, Std.Legacy.Range.forIn_eq_forIn_range', Id.run, List.forIn_pure_yield_eq_foldl]
  rfl

/-- The rows `r < n - o` of `pTimes`: `P₁` and `P₂` terms. -/
theorem addsTerm_pTimes_rows (p1 p2 x : ByteArray) :
    AddsTerm (fun acc => (List.range' 0 p.v).foldl (fun acc r => (List.range' 0 p.o).foldl
      (fun acc c => axpy acc (r * p.m) x[p.v + c]! p2 ((r * p.o + c) * p.m) p.m)
      ((List.range' r (p.v - r)).foldl (fun acc c =>
        axpy acc (r * p.m) x[c]! p1 (triIndex p.v r c * p.m) p.m) acc)) acc) (p.n * p.m)
      (fun j => ((List.range' 0 p.v).map fun r =>
        ((List.range' r (p.v - r)).map fun c =>
          axpyTerm (r * p.m) x[c]! p1 (triIndex p.v r c * p.m) p.m j).sum +
        ((List.range' 0 p.o).map fun c =>
          axpyTerm (r * p.m) x[p.v + c]! p2 ((r * p.o + c) * p.m) p.m j).sum).sum) := by
  have hv : p.v ≤ p.n := Nat.sub_le _ _
  exact AddsTerm.foldl _ fun r hr =>
    (AddsTerm.foldl _ fun _ _ => AddsTerm.axpy _ _ _ (block_end_le (by simp at hr; omega))).comp
    (AddsTerm.foldl _ fun _ _ => AddsTerm.axpy _ _ _ (block_end_le (by simp at hr; omega)))

/-- The rows `n - o + a` of `pTimes`: `P₃` terms. -/
theorem addsTerm_pTimes_oil (hon : p.o ≤ p.n) (p3 x : ByteArray) :
    AddsTerm (fun acc => (List.range' 0 p.o).foldl (fun acc a =>
      (List.range' a (p.o - a)).foldl (fun acc b =>
        axpy acc ((p.v + a) * p.m) x[p.v + b]! p3 (triIndex p.o a b * p.m) p.m) acc) acc)
      (p.n * p.m)
      (fun j => ((List.range' 0 p.o).map fun a => ((List.range' a (p.o - a)).map fun b =>
        axpyTerm ((p.v + a) * p.m) x[p.v + b]! p3 (triIndex p.o a b * p.m) p.m j).sum).sum) := by
  have hn : p.n = p.v + p.o := by unfold v; omega
  exact AddsTerm.foldl _ fun a ha => AddsTerm.foldl _ fun _ _ =>
    AddsTerm.axpy _ _ _ (block_end_le (by simp at ha; omega))

/-- Entry `j` of `pTimes`: the rows' terms plus the oil rows' terms. -/
theorem val_pTimes (hon : p.o ≤ p.n) (p1 p2 p3 x : ByteArray) (j : Nat) :
    val (p.pTimes p1 p2 p3 x)[j]! =
      ((List.range' 0 p.v).map fun r =>
        ((List.range' r (p.v - r)).map fun c =>
          axpyTerm (r * p.m) x[c]! p1 (triIndex p.v r c * p.m) p.m j).sum +
        ((List.range' 0 p.o).map fun c =>
          axpyTerm (r * p.m) x[p.v + c]! p2 ((r * p.o + c) * p.m) p.m j).sum).sum +
      ((List.range' 0 p.o).map fun a => ((List.range' a (p.o - a)).map fun b =>
        axpyTerm ((p.v + a) * p.m) x[p.v + b]! p3 (triIndex p.o a b * p.m) p.m j).sum).sum := by
  rw [pTimes_eq_foldl, (p.addsTerm_pTimes_oil hon p3 x).val_apply
    ((p.addsTerm_pTimes_rows p1 p2 x) _ (size_mk_replicate _ _)).1,
    (p.addsTerm_pTimes_rows p1 p2 x).val_apply (size_mk_replicate _ _), getElem!_replicate_zero,
    val_zero, zero_add]

/-- **`pTimes` computes `Pₖ x`** on the vinegar rows. -/
theorem mvec_pTimes_inl (hon : p.o ≤ p.n) (p1 p2 p3 x : ByteArray) (r : Fin p.v) :
    p.mvec (p.pTimes p1 p2 p3 x) (r.val * p.m) =
      fun k => (p.pMat p1 p2 p3 k *ᵥ p.sumVec x 0) (Sum.inl r) := by
  funext k
  simp only [mvec]
  rw [val_pTimes p hon]
  have hoil : ∀ a : Nat, ((List.range' a (p.o - a)).map fun b =>
      axpyTerm ((p.v + a) * p.m) x[p.v + b]! p3 (triIndex p.o a b * p.m) p.m
        (r.val * p.m + k)).sum = 0 := by
    intro a
    have hne : p.v + a ≠ r.val := by have := r.isLt; omega
    simp [axpyTerm_block k.isLt, hne]
  simp only [hoil, List.map_const', List.sum_replicate, smul_zero, add_zero, sum_map_range'_zero]
  rw [Finset.sum_eq_single r]
  · simp only [axpyTerm_block k.isLt, ↓reduceIte, sum_map_range'_eq_sum_ite]
    simp only [pMat, sumVec, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, Sum.elim_inl, Sum.elim_inr, p1Mat, p2Mat, vecOf, Nat.zero_add]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ => ?_)
      (Finset.sum_congr rfl fun c _ => mul_comm _ _)
    simp only [Fin.le_def]
    split_ifs <;> ring
  · intro r' _ hr'
    have h : r'.val ≠ r.val := fun h => hr' (Fin.ext h)
    simp [axpyTerm_block k.isLt, h]
  · simp

/-- **`pTimes` computes `Pₖ x`** on the oil rows. -/
theorem mvec_pTimes_inr (hon : p.o ≤ p.n) (p1 p2 p3 x : ByteArray) (a : Fin p.o) :
    p.mvec (p.pTimes p1 p2 p3 x) ((p.v + a.val) * p.m) =
      fun k => (p.pMat p1 p2 p3 k *ᵥ p.sumVec x 0) (Sum.inr a) := by
  funext k
  simp only [mvec]
  rw [val_pTimes p hon]
  have hrows : ∀ r ∈ List.range' 0 p.v,
      ((List.range' r (p.v - r)).map fun c =>
        axpyTerm (r * p.m) x[c]! p1 (triIndex p.v r c * p.m) p.m ((p.v + a.val) * p.m + k)).sum +
      ((List.range' 0 p.o).map fun c =>
        axpyTerm (r * p.m) x[p.v + c]! p2 ((r * p.o + c) * p.m) p.m
          ((p.v + a.val) * p.m + k)).sum = 0 := by
    intro r hr
    have hne : r ≠ p.v + a.val := by simp at hr; omega
    simp [axpyTerm_block k.isLt, hne]
  rw [List.map_congr_left hrows]
  simp only [List.map_const', List.sum_replicate, smul_zero, zero_add, sum_map_range'_zero]
  rw [Finset.sum_eq_single a]
  · simp only [axpyTerm_block k.isLt, ↓reduceIte, sum_map_range'_eq_sum_ite]
    simp only [pMat, sumVec, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, p3Mat, vecOf]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Fin.le_def]
    split_ifs <;> ring
  · intro a' _ ha'
    have h : a'.val ≠ a.val := fun h => ha' (Fin.ext h)
    simp [axpyTerm_block k.isLt, h]
  · simp


/-- **`dot` with `pTimes` is the quadratic form** `(sᵀ Pₖ s')ₖ`. -/
theorem mvec_dot_pTimes (hon : p.o ≤ p.n) (p1 p2 p3 x y : ByteArray) :
    p.mvec (p.dot x (p.pTimes p1 p2 p3 y) p.n) 0 =
      fun k => p.sumVec x 0 ⬝ᵥ (p.pMat p1 p2 p3 k *ᵥ p.sumVec y 0) := by
  rw [mvec_dot_split p hon]
  funext k
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    p.mvec_pTimes_inl hon, p.mvec_pTimes_inr hon, dotProduct, Fintype.sum_sum_type, sumVec,
    Sum.elim_inl, Sum.elim_inr, vecOf, Nat.zero_add]

/-- **`dot` with `Λ` is the product** `Λ s`. -/
theorem mvec_dot_lam (hon : p.o ≤ p.n) (lam x : ByteArray) :
    p.mvec (p.dot x lam p.n) 0 = p.lamMat lam *ᵥ p.sumVec x 0 := by
  rw [mvec_dot_split p hon]
  funext k
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mvec, mulVec,
    dotProduct, Fintype.sum_sum_type, lamMat, sumVec, Sum.elim_inl, Sum.elim_inr, vecOf,
    Nat.zero_add, mul_comm]


/-- `evalPublicMap` as nested folds. -/
theorem evalPublicMap_eq_foldl (p1 p2 p3 lam : ByteArray) (ss : Array ByteArray) :
    p.evalPublicMap p1 p2 p3 lam ss =
      (List.range' 0 p.k).foldl (fun acc i => (List.range' i (p.k - i)).foldl (fun acc j =>
        addInto acc 0 (p.mulE i j (if i = j then p.dot ss[i]! (ss.map (p.pTimes p1 p2 p3))[i]! p.n
          else addInto (p.dot ss[i]! (ss.map (p.pTimes p1 p2 p3))[j]! p.n) 0
            (p.dot ss[j]! (ss.map (p.pTimes p1 p2 p3))[i]! p.n) 0 p.m)) 0 p.m)
        (addInto acc 0 (p.mulE i 0 (p.dot ss[i]! lam p.n)) 0 p.m))
      (ByteArray.mk (Array.replicate p.m 0)) := by
  simp [evalPublicMap, Std.Legacy.Range.forIn_eq_forIn_range', Id.run,
    List.forIn_pure_yield_eq_foldl]
  rfl

/-- What `addInto` of an `m`-vector into `[0, m)` adds to entry `k < m`. -/
theorem addTerm_zero (x : ByteArray) (k : Fin p.m) : addTerm 0 x 0 p.m k = p.mvec x 0 k := by
  simp only [addTerm, Nat.zero_add, Nat.zero_le, true_and, k.isLt, ↓reduceIte, Nat.sub_zero, mvec]

/-- `mulE i 0` applies `E_{i0}`. -/
theorem mvec_mulE_zero (hk : 0 < p.k) (i : Fin p.k) (u : ByteArray) :
    p.mvec (p.mulE i 0 u) 0 = p.whipMap i ⟨0, hk⟩ (p.mvec u 0) :=
  p.mvec_mulE i ⟨0, hk⟩ u

/-- `addInto` of two `m`-vectors adds them. -/
theorem mvec_addInto (x y : ByteArray) (hx : x.size = p.m) :
    p.mvec (addInto x 0 y 0 p.m) 0 = p.mvec x 0 + p.mvec y 0 := by
  funext k
  simp only [mvec, Pi.add_apply, Nat.zero_add]
  rw [val_addInto _ _ _ _ _ (by omega), addTerm_zero]
  simp only [mvec, Nat.zero_add]

/-- **`evalPublicMap` computes the whipped map plus the linear term**,
`P*(s) + Σᵢ E_{i0} Λ sᵢ`. -/
theorem mvec_evalPublicMap (hon : p.o ≤ p.n) (hk : 0 < p.k) (p1 p2 p3 lam : ByteArray)
    (ss : Array ByteArray) (hss : ss.size = p.k) :
    p.mvec (p.evalPublicMap p1 p2 p3 lam ss) 0 =
      whippedEval (fun k => p.pMat p1 p2 p3 k) p.whipMap (fun i => p.sumVec ss[i.val]! 0) +
      linearTerm (fun i => p.whipMap i ⟨0, hk⟩) (p.lamMat lam)
        (fun i => p.sumVec ss[i.val]! 0) := by
  have hadd : AddsTerm (fun acc => (List.range' 0 p.k).foldl (fun acc i =>
      (List.range' i (p.k - i)).foldl (fun acc j =>
        addInto acc 0 (p.mulE i j (if i = j then p.dot ss[i]! (ss.map (p.pTimes p1 p2 p3))[i]! p.n
          else addInto (p.dot ss[i]! (ss.map (p.pTimes p1 p2 p3))[j]! p.n) 0
            (p.dot ss[j]! (ss.map (p.pTimes p1 p2 p3))[i]! p.n) 0 p.m)) 0 p.m)
        (addInto acc 0 (p.mulE i 0 (p.dot ss[i]! lam p.n)) 0 p.m)) acc) p.m
      (fun j' => ((List.range' 0 p.k).map fun i =>
        addTerm 0 (p.mulE i 0 (p.dot ss[i]! lam p.n)) 0 p.m j' +
        ((List.range' i (p.k - i)).map fun j =>
          addTerm 0 (p.mulE i j (if i = j then p.dot ss[i]! (ss.map (p.pTimes p1 p2 p3))[i]! p.n
            else addInto (p.dot ss[i]! (ss.map (p.pTimes p1 p2 p3))[j]! p.n) 0
              (p.dot ss[j]! (ss.map (p.pTimes p1 p2 p3))[i]! p.n) 0 p.m)) 0 p.m j').sum).sum) :=
    AddsTerm.foldl _ fun _ _ => (AddsTerm.addInto _ _ (by omega)).comp
      (AddsTerm.foldl _ fun _ _ => AddsTerm.addInto _ _ (by omega))
  funext k
  rw [mvec, evalPublicMap_eq_foldl, hadd.val_apply (size_mk_replicate _ _), getElem!_replicate_zero,
    val_zero, zero_add]
  simp only [sum_map_range'_zero, sum_map_range'_eq_sum_ite, Nat.zero_add, addTerm_zero,
    mvec_mulE_zero p hk, mvec_mulE, Pi.add_apply, whippedEval, linearTerm, Finset.sum_apply,
    Finset.sum_add_distrib]
  rw [add_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    (Finset.sum_congr rfl fun i _ => ?_)
  · have hmap : ∀ i : Fin p.k, (ss.map (p.pTimes p1 p2 p3))[i.val]! =
        p.pTimes p1 p2 p3 ss[i.val]! := fun i => by
      have hi : i.val < ss.size := by rw [hss]; exact i.isLt
      have hi' : i.val < (ss.map (p.pTimes p1 p2 p3)).size := by simpa using hi
      rw [getElem!_pos (ss.map (p.pTimes p1 p2 p3)) i.val hi', getElem!_pos ss i.val hi,
        Array.getElem_map]
    by_cases hij : i ≤ j
    · have hij' : i.val ≤ j.val := hij
      by_cases heq : i = j
      · subst heq
        simp only [hij, hij', ↓reduceIte, hmap, mvec_dot_pTimes p hon]
        rfl
      · have heq' : i.val ≠ j.val := fun h => heq (Fin.ext h)
        simp only [hij, hij', heq, heq', ↓reduceIte, hmap]
        rw [mvec_addInto _ _ _ (size_dot ..), mvec_dot_pTimes p hon, mvec_dot_pTimes p hon,
          QuadSystem.polar_eq_add]
        rfl
    · have hij' : ¬ i.val ≤ j.val := hij
      simp only [hij, hij', ↓reduceIte, Pi.zero_apply]
  · rw [mvec_dot_lam p hon]

end ParamSet

end MAYO
