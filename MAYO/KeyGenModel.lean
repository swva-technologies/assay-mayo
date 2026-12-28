/-
  assay-mayo - MAYO signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import MAYO.KeyGen
public import MAYO.Model

/-!
# Key generation's `P₃` (proofs)

Key generation computes `T = P₁ O + P₂` (`p2Mat_p1OPlusP2`), the product `X = Oᵀ T`
(`val_p3Product`) and stores the upper-triangular form of `X` (`p3Mat_p3_eq`): the public key's
`P₃` is Assay's `publicP3`, `upper(Oᵀ P₁ O + Oᵀ P₂)` (`p3Mat_p3`).
-/

@[expose] public section

namespace MAYO

open Assay Assay.Kat.Bytes Assay.Multivariate Matrix

namespace ParamSet

variable (p : ParamSet)

/-- Of a triple sum of `axpy` terms over the blocks `(i', j')` of a `d × o` matrix stored row
by row, the middle index running over `L i'`, only block `(i, j)` reaches coordinate `k` of
entry `(i, j)`. -/
theorem sum_rect_blocks {d : Nat} (i : Fin d) (j : Fin p.o) (k : Fin p.m) (L : Nat → List Nat)
    (c : Nat → Nat → Nat → UInt8) (x : ByteArray) (xOff : Nat → Nat → Nat → Nat) :
    ((List.range' 0 d).map fun i' => ((L i').map fun l => ((List.range' 0 p.o).map fun j' =>
      axpyTerm ((i' * p.o + j') * p.m) (c i' l j') x (xOff i' l j') p.m
        ((i.val * p.o + j) * p.m + k)).sum).sum).sum =
    ((L i).map fun l => val (c i l j) * val x[xOff i l j + k]!).sum := by
  simp only [axpyTerm_block k.isLt, sum_map_range'_zero, row_index_eq_iff, ite_and]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    have h : i'.val ≠ i.val := fun h => hi' (Fin.ext h)
    simp [h]
  · simp

/-- `p1OPlusP2` as nested folds. -/
theorem p1OPlusP2_eq_foldl (e : Expanded) : p.p1OPlusP2 e =
    (List.range' 0 p.v).foldl (fun acc i => (List.range' i (p.v - i)).foldl (fun acc k =>
      (List.range' 0 p.o).foldl (fun acc j =>
        axpy acc ((i * p.o + j) * p.m) e.o[k * p.o + j]! e.p1 (triIndex p.v i k * p.m) p.m) acc)
      acc) e.p2 := by
  simp [p1OPlusP2, Std.Legacy.Range.forIn_eq_forIn_range', Id.run,
    List.forIn_pure_yield_eq_foldl]
  rfl

/-- `p1OPlusP2`'s loops add one `axpy` term per triple `i ≤ k`, `j`. -/
theorem addsTerm_p1OPlusP2 (e : Expanded) :
    AddsTerm (fun acc => (List.range' 0 p.v).foldl (fun acc i =>
      (List.range' i (p.v - i)).foldl (fun acc k => (List.range' 0 p.o).foldl (fun acc j =>
        axpy acc ((i * p.o + j) * p.m) e.o[k * p.o + j]! e.p1 (triIndex p.v i k * p.m) p.m) acc)
        acc) acc) (p.v * p.o * p.m)
      (fun j' => ((List.range' 0 p.v).map fun i => ((List.range' i (p.v - i)).map fun k =>
        ((List.range' 0 p.o).map fun j => axpyTerm ((i * p.o + j) * p.m) e.o[k * p.o + j]! e.p1
          (triIndex p.v i k * p.m) p.m j').sum).sum).sum) :=
  AddsTerm.foldl _ fun _ hi => AddsTerm.foldl _ fun _ _ => AddsTerm.foldl _ fun _ hj =>
    AddsTerm.axpy _ _ _ (block_end_le (mul_add_lt_mul (by simp at hi; omega)
      (by simp at hj; omega)))

/-- **`p1OPlusP2` computes `P₁ O + P₂`**, coordinate by coordinate. -/
theorem p2Mat_p1OPlusP2 (e : Expanded) (hp2 : e.p2.size = p.v * p.o * p.m) (k : Fin p.m) :
    p.p2Mat (p.p1OPlusP2 e) k = p.p2Mat e.p2 k + p.p1Mat e.p1 k * p.oMat e.o := by
  ext i j
  simp only [p2Mat, Matrix.add_apply, Matrix.mul_apply]
  rw [p1OPlusP2_eq_foldl, (p.addsTerm_p1OPlusP2 e).val_apply hp2, sum_rect_blocks,
    sum_map_range'_eq_sum_ite]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [p1Mat, oMat, Fin.le_def]
  split_ifs <;> simp [mul_comm]

/-- The size of `p1OPlusP2`. -/
theorem size_p1OPlusP2 (e : Expanded) (hp2 : e.p2.size = p.v * p.o * p.m) :
    (p.p1OPlusP2 e).size = p.v * p.o * p.m := by
  rw [p1OPlusP2_eq_foldl]
  exact ((p.addsTerm_p1OPlusP2 e) _ hp2).1

/-- `X = Oᵀ T`, all `o × o` entries: the first loop of `p3`. -/
def p3Product (e : Expanded) (t : ByteArray) : ByteArray :=
  (List.range' 0 p.o).foldl (fun acc a => (List.range' 0 p.v).foldl (fun acc i =>
    (List.range' 0 p.o).foldl (fun acc b =>
      axpy acc ((a * p.o + b) * p.m) e.o[i * p.o + a]! t ((i * p.o + b) * p.m) p.m) acc) acc)
    (ByteArray.mk (Array.replicate (p.o * p.o * p.m) 0))

/-- One step of `p3`'s second loop: add `X_ab` and, above the diagonal, `X_ba` into entry
`(a, b)` of the triangle. -/
def p3Step (x : ByteArray) (a b : Nat) (acc : ByteArray) : ByteArray :=
  let out := addInto acc (triIndex p.o a b * p.m) x ((a * p.o + b) * p.m) p.m
  if a < b then addInto out (triIndex p.o a b * p.m) x ((b * p.o + a) * p.m) p.m else out

/-- `p3` as the product `X = Oᵀ T` and the fold of `p3Step`. -/
theorem p3_eq_foldl (e : Expanded) (t : ByteArray) : p.p3 e t =
    (List.range' 0 p.o).foldl (fun acc a => (List.range' a (p.o - a)).foldl
      (fun acc b => p.p3Step (p.p3Product e t) a b acc) acc)
      (ByteArray.mk (Array.replicate (triangle p.o * p.m) 0)) := by
  simp [p3, p3Step, p3Product, Std.Legacy.Range.forIn_eq_forIn_range', Id.run,
    Assay.ite_pure_yield, List.forIn_pure_yield_eq_foldl]
  rfl

/-- **The product loop computes `Oᵀ T`**, coordinate by coordinate. -/
theorem val_p3Product (e : Expanded) (t : ByteArray) (a b : Fin p.o) (k : Fin p.m) :
    val (p.p3Product e t)[(a.val * p.o + b) * p.m + k]! =
      ((p.oMat e.o)ᵀ * p.p2Mat t k) a b := by
  have hadd : AddsTerm (fun acc => (List.range' 0 p.o).foldl (fun acc a =>
      (List.range' 0 p.v).foldl (fun acc i => (List.range' 0 p.o).foldl (fun acc b =>
        axpy acc ((a * p.o + b) * p.m) e.o[i * p.o + a]! t ((i * p.o + b) * p.m) p.m) acc) acc)
        acc) (p.o * p.o * p.m)
      (fun j' => ((List.range' 0 p.o).map fun a => ((List.range' 0 p.v).map fun i =>
        ((List.range' 0 p.o).map fun b => axpyTerm ((a * p.o + b) * p.m) e.o[i * p.o + a]! t
          ((i * p.o + b) * p.m) p.m j').sum).sum).sum) :=
    AddsTerm.foldl _ fun _ ha => AddsTerm.foldl _ fun _ _ => AddsTerm.foldl _ fun _ hb =>
      AddsTerm.axpy _ _ _ (block_end_le (mul_add_lt_mul (by simp at ha; omega)
        (by simp at hb; omega)))
  rw [p3Product, hadd.val_apply (size_mk_replicate _ _), getElem!_replicate_zero, val_zero,
    zero_add,
    sum_rect_blocks, sum_map_range'_zero]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, oMat, p2Mat]

/-- `p3Step` adds `X_ab` and, above the diagonal, `X_ba` to the slice of entry `(a, b)`. -/
theorem addsTerm_p3Step (x : ByteArray) {a b : Nat} (ha : a ≤ b) (hb : b < p.o) :
    AddsTerm (p.p3Step x a b) (triangle p.o * p.m)
      (fun j => addTerm (triIndex p.o a b * p.m) x ((a * p.o + b) * p.m) p.m j +
        if a < b then addTerm (triIndex p.o a b * p.m) x ((b * p.o + a) * p.m) p.m j else 0) := by
  have hoff : triIndex p.o a b * p.m + p.m ≤ triangle p.o * p.m :=
    block_end_le (triIndex_lt_triangle ha hb)
  have h := (AddsTerm.addInto x ((a * p.o + b) * p.m) hoff).comp
    (AddsTerm.ite (a < b) (AddsTerm.addInto x ((b * p.o + a) * p.m) hoff) AddsTerm.id)
  convert h using 1
  · funext acc
    unfold p3Step
    by_cases hab : a < b <;> simp [hab]
  · funext j
    by_cases hab : a < b <;> simp [hab]

/-- **`p3` stores `upper(X)`**: entry `(a, b)` of the triangle is `upper(X)_ab` for the
product `X` read as an `o × o` matrix. -/
theorem p3Mat_p3_eq (e : Expanded) (t : ByteArray) (k : Fin p.m) :
    p.p3Mat (p.p3 e t) k =
      upper (fun (a b : Fin p.o) => val (p.p3Product e t)[(a.val * p.o + b) * p.m + k]!) := by
  set x := p.p3Product e t
  ext a b
  have hadd : AddsTerm (fun acc => (List.range' 0 p.o).foldl (fun acc a' =>
      (List.range' a' (p.o - a')).foldl (fun acc b' => p.p3Step x a' b' acc) acc) acc)
      (triangle p.o * p.m)
      (fun j => ((List.range' 0 p.o).map fun a' => ((List.range' a' (p.o - a')).map fun b' =>
        addTerm (triIndex p.o a' b' * p.m) x ((a' * p.o + b') * p.m) p.m j +
          if a' < b' then addTerm (triIndex p.o a' b' * p.m) x ((b' * p.o + a') * p.m) p.m j
          else 0).sum).sum) :=
    AddsTerm.foldl _ fun _ ha => AddsTerm.foldl _ fun _ hb =>
      p.addsTerm_p3Step x (by simp at hb; omega) (by simp at ha hb; omega)
  simp only [p3Mat, upper, Fin.le_def]
  by_cases hab : a.val ≤ b.val
  · simp only [hab, ite_true]
    rw [p3_eq_foldl, hadd.val_apply (size_mk_replicate _ _), getElem!_replicate_zero, val_zero,
      zero_add,
      sum_map_range'_zero]
    simp only [sum_map_range'_eq_sum_ite, addTerm_block k.isLt]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · by_cases hlt : a.val < b.val
      · simp [hab, hlt, Fin.lt_def]
      · have heq : a = b := Fin.ext (by omega)
        subst heq
        simp
    · intro b' _ hb'
      by_cases h : a.val ≤ b'.val
      · have hne : triIndex p.o a b' ≠ triIndex p.o a b :=
          fun h' => hb' (Fin.ext (triIndex_inj h b'.isLt hab b.isLt h').2)
        simp [h, hne]
      · simp [h]
    · simp
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun b' _ => ?_
      by_cases h : a'.val ≤ b'.val
      · have hne : triIndex p.o a' b' ≠ triIndex p.o a b :=
          fun h' => ha' (Fin.ext (triIndex_inj h b'.isLt hab b.isLt h').1)
        simp [h, hne]
      · simp [h]
    · simp
  · have h1 : ¬ a < b := fun h => hab (le_of_lt h)
    have h2 : ¬ a = b := fun h => hab (h ▸ le_refl _)
    simp only [hab, h1, h2, ite_false]

/-- **The public key's `P₃` is Assay's `publicP3`**: `upper(Oᵀ P₁ O + Oᵀ P₂)`. -/
theorem p3Mat_p3 (e : Expanded) (hp2 : e.p2.size = p.v * p.o * p.m) (k : Fin p.m) :
    p.p3Mat (p.p3 e (p.p1OPlusP2 e)) k =
      publicP3 (p.oMat e.o) (p.p1Mat e.p1 k) (p.p2Mat e.p2 k) := by
  rw [p3Mat_p3_eq, publicP3]
  congr 1
  ext a b
  rw [val_p3Product, p2Mat_p1OPlusP2 _ _ hp2, Matrix.mul_add, Matrix.mul_assoc, add_comm]

end ParamSet

end MAYO
