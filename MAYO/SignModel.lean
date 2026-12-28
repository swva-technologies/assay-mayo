/-
  assay-mayo - MAYO signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import MAYO.VerifyModel

/-!
# The signer's linear system (proofs)

`mMat` computes `Mᵢ = vᵢᵀ S` and, for `i = 0`, adds `Λ_v O + Λ_o` (`mvec_mMat`);
`systemColumns` computes the columns `Σⱼ E_{ij} Mⱼ[:, c]` of `A` (`mvec_systemColumns`);
`targetVector` computes `t + P*(v) + Σᵢ E_{i0} Λ (vᵢ, 0)` at the vinegar points
(`mvec_targetVector`). So a solution `x` of `A x = y` gives signature points that the public
map sends to `t` (`whippedEval_signature_eq_of_dot_eq`).
-/

@[expose] public section

namespace MAYO

open Assay Assay.Kat.Bytes Assay.Multivariate Matrix

/-- An entry of a slice of a byte array, in range or not. -/
theorem getElem!_extract (b : ByteArray) (o e i : Nat) :
    (b.extract o e)[i]! = if o + i < e then b[o + i]! else 0 := by
  by_cases h1 : i < (b.extract o e).size
  · rw [getElem!_pos _ i h1, ByteArray.getElem_extract]
    simp only [ByteArray.size_extract] at h1
    rw [getElem!_pos b _ (by omega)]
    simp only [show o + i < e by omega, ↓reduceIte]
  · rw [getElem!_neg _ i h1]
    simp only [ByteArray.size_extract, not_lt] at h1
    split_ifs with h2
    · rw [getElem!_neg b _ (by omega)]
    · rfl

/-- A sum over `r < k o` as a double sum over `i < k`, `c < o`, with `r = i o + c`. -/
theorem sum_fin_mul {M : Type*} [AddCommMonoid M] (f : Nat → M) (k o : Nat) :
    ∑ r : Fin (k * o), f r.val = ∑ i : Fin k, ∑ c : Fin o, f (i.val * o + c.val) := by
  have hin : ∀ i : Fin k, ∑ c : Fin o, f (i.val * o + c.val) =
      ∑ c ∈ Finset.range o, f (i.val * o + c) :=
    fun i => Fin.sum_univ_eq_sum_range (fun c => f (i.val * o + c)) o
  rw [Fin.sum_univ_eq_sum_range f, Finset.sum_congr rfl fun i _ => hin i,
    Fin.sum_univ_eq_sum_range (fun i => ∑ c ∈ Finset.range o, f (i * o + c)) k]
  clear hin
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

namespace ParamSet

variable (p : ParamSet)

/-- The `m`-vector of a slice is the `m`-vector at its offset. -/
theorem mvec_slice (b : ByteArray) (off : Nat) : p.mvec (slice b off p.m) 0 = p.mvec b off := by
  funext k
  simp only [mvec, slice, getElem!_extract, Nat.zero_add, Nat.add_lt_add_iff_left, k.isLt,
    ↓reduceIte]

/-- `mMat` as folds: the products with `L`, and for `i = 0` the columns of `Λ`. -/
theorem mMat_eq_foldl (e : Expanded) (lm lam vi : ByteArray) (first : Bool) :
    p.mMat e lm lam vi first =
      let base := (List.range' 0 p.v).foldl (fun acc a => (List.range' 0 p.o).foldl
        (fun acc c => axpy acc (c * p.m) vi[a]! lm ((a * p.o + c) * p.m) p.m) acc)
        (ByteArray.mk (Array.replicate (p.o * p.m) 0))
      if first then (List.range' 0 p.o).foldl (fun acc c =>
        addInto ((List.range' 0 p.v).foldl (fun acc a =>
          axpy acc (c * p.m) e.o[a * p.o + c]! lam (a * p.m) p.m) acc)
          (c * p.m) lam ((p.v + c) * p.m) p.m) base
      else base := by
  cases first <;>
    simp [mMat, Std.Legacy.Range.forIn_eq_forIn_range', Id.run, List.forIn_pure_yield_eq_foldl] <;>
    rfl

/-- **`mMat` computes `Mᵢ = vᵢᵀ L`**, plus `Λ_v O + Λ_o` for `i = 0`, column by column. -/
theorem mvec_mMat (e : Expanded) (lm lam vi : ByteArray) (first : Bool) (c : Fin p.o) :
    p.mvec (p.mMat e lm lam vi first) (c.val * p.m) = fun k : Fin p.m =>
      (∑ a : Fin p.v, val vi[a.val]! * val lm[(a.val * p.o + c) * p.m + k.val]!) +
      if first then (∑ a : Fin p.v, val e.o[a.val * p.o + c]! * val lam[a.val * p.m + k.val]!) +
        val lam[(p.v + c.val) * p.m + k.val]! else 0 := by
  have hbase : AddsTerm (fun acc => (List.range' 0 p.v).foldl (fun acc a =>
      (List.range' 0 p.o).foldl (fun acc c =>
        axpy acc (c * p.m) vi[a]! lm ((a * p.o + c) * p.m) p.m) acc) acc) (p.o * p.m)
      (fun j => ((List.range' 0 p.v).map fun a => ((List.range' 0 p.o).map fun c =>
        axpyTerm (c * p.m) vi[a]! lm ((a * p.o + c) * p.m) p.m j).sum).sum) :=
    AddsTerm.foldl _ fun _ _ => AddsTerm.foldl _ fun _ hc =>
      AddsTerm.axpy _ _ _ (block_end_le (by simp at hc; omega))
  have hlam : AddsTerm (fun acc => (List.range' 0 p.o).foldl (fun acc c =>
      addInto ((List.range' 0 p.v).foldl (fun acc a =>
        axpy acc (c * p.m) e.o[a * p.o + c]! lam (a * p.m) p.m) acc)
        (c * p.m) lam ((p.v + c) * p.m) p.m) acc) (p.o * p.m)
      (fun j => ((List.range' 0 p.o).map fun c =>
        ((List.range' 0 p.v).map fun a => axpyTerm (c * p.m) e.o[a * p.o + c]! lam (a * p.m) p.m j
          ).sum + addTerm (c * p.m) lam ((p.v + c) * p.m) p.m j).sum) :=
    AddsTerm.foldl _ fun _ hc =>
      (AddsTerm.foldl _ fun _ _ => AddsTerm.axpy _ _ _ (block_end_le (by simp at hc; omega))).comp
        (AddsTerm.addInto _ _ (block_end_le (by simp at hc; omega)))
  funext k
  have hb := (hbase _ (size_zeros (p.o * p.m))).1
  rw [mvec, mMat_eq_foldl]
  dsimp only
  cases first
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [hbase.val_apply (size_zeros _), getElem!_replicate_zero, val_zero, zero_add]
    simp only [sum_map_range'_zero, axpyTerm_block k.isLt, Fin.val_inj, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  · simp only [↓reduceIte]
    rw [hlam.val_apply hb, hbase.val_apply (size_zeros _), getElem!_replicate_zero, val_zero,
      zero_add]
    simp only [sum_map_range'_zero, axpyTerm_block k.isLt, addTerm_block k.isLt, Fin.val_inj,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_add_distrib,
      Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- **`Mᵢ x`**: a combination of the columns of `mMat` is `(vᵢᵀ Sₖ x)ₖ`, plus `Λ (O x, x)` for
`i = 0`. -/
theorem sum_smul_mvec_mMat (e : Expanded) (hp2 : e.p2.size = p.v * p.o * p.m)
    (lam vi x : ByteArray) (xOff : Nat) (first : Bool) :
    ∑ c : Fin p.o, val x[xOff + c.val]! • p.mvec (p.mMat e (p.lMat e) lam vi first) (c.val * p.m) =
      (fun k => vecOf vi 0 p.v ⬝ᵥ
        (signMatrix (p.oMat e.o) (p.p1Mat e.p1) (p.p2Mat e.p2) k *ᵥ vecOf x xOff p.o)) +
      if first then p.lamMat lam *ᵥ oilVector (p.oMat e.o) (vecOf x xOff p.o) else 0 := by
  funext k
  simp only [mvec_mMat, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    p.val_lMat e hp2]
  cases first
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Pi.zero_apply, dotProduct, mulVec,
      vecOf, Nat.zero_add, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  · simp only [↓reduceIte, dotProduct, mulVec, vecOf, Nat.zero_add, Finset.mul_sum, mul_add,
      Finset.sum_add_distrib, oilVector, lamMat, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr]
    refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by
        simp only [oMat]; ring
    · exact Finset.sum_congr rfl fun c _ => by ring

/-- `systemColumns` as nested folds. -/
theorem systemColumns_eq_foldl (ms : Array ByteArray) : p.systemColumns ms =
    (List.range' 0 p.k).foldl (fun acc i => (List.range' 0 p.k).foldl (fun acc j =>
      (List.range' 0 p.o).foldl (fun acc c =>
        addInto acc ((i * p.o + c) * p.m) (p.mulE i j (slice ms[j]! (c * p.m) p.m)) 0 p.m) acc)
      acc) (ByteArray.mk (Array.replicate (p.k * p.o * p.m) 0)) := by
  simp [systemColumns, Std.Legacy.Range.forIn_eq_forIn_range', Id.run,
    List.forIn_pure_yield_eq_foldl]
  rfl

/-- `systemColumns`'s loops add one term per triple `i`, `j`, `c`. -/
theorem addsTerm_systemColumns (ms : Array ByteArray) :
    AddsTerm (fun acc => (List.range' 0 p.k).foldl (fun acc i =>
      (List.range' 0 p.k).foldl (fun acc j => (List.range' 0 p.o).foldl (fun acc c =>
        addInto acc ((i * p.o + c) * p.m) (p.mulE i j (slice ms[j]! (c * p.m) p.m)) 0 p.m) acc)
        acc) acc) (p.k * p.o * p.m)
      (fun j' => ((List.range' 0 p.k).map fun i => ((List.range' 0 p.k).map fun j =>
        ((List.range' 0 p.o).map fun c => addTerm ((i * p.o + c) * p.m)
          (p.mulE i j (slice ms[j]! (c * p.m) p.m)) 0 p.m j').sum).sum).sum) :=
  AddsTerm.foldl _ fun _ hi => AddsTerm.foldl _ fun _ _ => AddsTerm.foldl _ fun _ hc =>
    AddsTerm.addInto _ _ (block_end_le (mul_add_lt_mul (by simp at hi; omega)
      (by simp at hc; omega)))

/-- **`systemColumns` computes the columns of `A`**: column `c` of block `i` is
`Σⱼ E_{ij} Mⱼ[:, c]`. -/
theorem mvec_systemColumns (ms : Array ByteArray) (i : Fin p.k) (c : Fin p.o) :
    p.mvec (p.systemColumns ms) ((i.val * p.o + c) * p.m) =
      ∑ j : Fin p.k, p.whipMap i j (p.mvec ms[j.val]! (c.val * p.m)) := by
  funext k
  simp only [mvec, Finset.sum_apply]
  rw [systemColumns_eq_foldl, (p.addsTerm_systemColumns ms).val_apply (size_zeros _),
    getElem!_replicate_zero, val_zero, zero_add]
  simp only [addTerm_block k.isLt, sum_map_range'_zero, row_index_eq_iff, ite_and,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Fin.val_inj, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← p.mvec_slice ms[j.val]! (c.val * p.m), ← p.mvec_mulE]
  simp only [mvec, Nat.zero_add]

/-- **`A x`**: the system's matrix of the vinegar vectors `vs` times `x` is the whipped oil
part plus `Σᵢ E_{i0} Λ (O xᵢ, xᵢ)`. -/
theorem mvec_dot_systemColumns (e : Expanded) (hp2 : e.p2.size = p.v * p.o * p.m)
    (hk : 0 < p.k) (lam : ByteArray) (vs : Array ByteArray) (x : ByteArray) :
    p.mvec (p.dot x (p.systemColumns ((Array.range p.k).map fun i =>
      p.mMat e (p.lMat e) lam vs[i]! (i == 0))) (p.k * p.o)) 0 =
      whippedOilPart (p.oMat e.o) (p.p1Mat e.p1) (p.p2Mat e.p2) p.whipMap
        (fun i => vecOf vs[i.val]! 0 p.v) (fun i => vecOf x (i.val * p.o) p.o) +
      ∑ i : Fin p.k, p.whipMap i ⟨0, hk⟩
        (p.lamMat lam *ᵥ oilVector (p.oMat e.o) (vecOf x (i.val * p.o) p.o)) := by
  rw [mvec_dot, sum_fin_mul (fun r => val x[r]! • p.mvec _ (r * p.m))]
  simp only [mvec_systemColumns, Finset.smul_sum, ← map_smul]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
  simp only [← map_sum, getElem!_map_range_eq, Fin.isLt, ↓reduceIte]
  simp only [sum_smul_mvec_mMat p e hp2, map_add, Finset.sum_add_distrib,
    whippedOilPart_eq_sum _ _ _ _ p.whipMap_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single ⟨0, hk⟩]
  · simp
  · intro j _ hj
    have : (j.val == 0) = false := by
      simp only [beq_eq_false_iff_ne]; exact fun h => hj (Fin.ext h)
    simp [this]
  · simp

/-- `dot` with `p1Times` is the vinegar quadratic form `(aᵀ P₁ₖ b)ₖ`. -/
theorem mvec_dot_p1Times (e : Expanded) (x y : ByteArray) :
    p.mvec (p.dot x (p.p1Times e y) p.v) 0 =
      fun k => vecOf x 0 p.v ⬝ᵥ (p.p1Mat e.p1 k *ᵥ vecOf y 0 p.v) := by
  rw [mvec_dot]
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, p.mvec_p1Times, dotProduct, vecOf,
    Nat.zero_add]

/-- `dot` with `Λ` over the vinegar part is `Λ (a, 0)`. -/
theorem mvec_dot_lam_vinegar (lam x : ByteArray) :
    p.mvec (p.dot x lam p.v) 0 = p.lamMat lam *ᵥ vinegarVector (vecOf x 0 p.v) := by
  rw [mvec_dot]
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mvec, mulVec, dotProduct,
    Fintype.sum_sum_type, lamMat, vinegarVector, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    zero_mul, Finset.sum_const_zero, add_zero, vecOf, Nat.zero_add, mul_comm]

/-- `targetVector` as nested folds. -/
theorem targetVector_eq_foldl (e : Expanded) (lam t : ByteArray) (vs : Array ByteArray) :
    p.targetVector e lam t vs =
      (List.range' 0 p.k).foldl (fun acc i => (List.range' i (p.k - i)).foldl (fun acc j =>
        addInto acc 0 (p.mulE i j (if i = j then p.dot vs[i]! (vs.map (p.p1Times e))[i]! p.v
          else addInto (p.dot vs[i]! (vs.map (p.p1Times e))[j]! p.v) 0
            (p.dot vs[j]! (vs.map (p.p1Times e))[i]! p.v) 0 p.m)) 0 p.m)
        (addInto acc 0 (p.mulE i 0 (p.dot vs[i]! lam p.v)) 0 p.m)) t := by
  simp [targetVector, Std.Legacy.Range.forIn_eq_forIn_range', Id.run,
    List.forIn_pure_yield_eq_foldl]
  rfl

/-- **`targetVector` computes `t + P*(v) + Σᵢ E_{i0} Λ (vᵢ, 0)`** at the vinegar points
`(vᵢ, 0)` (in characteristic two, `t` minus them). -/
theorem mvec_targetVector (e : Expanded) (hk : 0 < p.k) (lam t : ByteArray) (ht : t.size = p.m)
    (vs : Array ByteArray) (hvs : vs.size = p.k) :
    p.mvec (p.targetVector e lam t vs) 0 = p.mvec t 0 +
      (whippedEval (publicSystem (p.oMat e.o) (p.p1Mat e.p1) (p.p2Mat e.p2)) p.whipMap
          (fun i => vinegarVector (vecOf vs[i.val]! 0 p.v)) +
        linearTerm (fun i => p.whipMap i ⟨0, hk⟩) (p.lamMat lam)
          (fun i => vinegarVector (vecOf vs[i.val]! 0 p.v))) := by
  have hadd : AddsTerm (fun acc => (List.range' 0 p.k).foldl (fun acc i =>
      (List.range' i (p.k - i)).foldl (fun acc j =>
        addInto acc 0 (p.mulE i j (if i = j then p.dot vs[i]! (vs.map (p.p1Times e))[i]! p.v
          else addInto (p.dot vs[i]! (vs.map (p.p1Times e))[j]! p.v) 0
            (p.dot vs[j]! (vs.map (p.p1Times e))[i]! p.v) 0 p.m)) 0 p.m)
        (addInto acc 0 (p.mulE i 0 (p.dot vs[i]! lam p.v)) 0 p.m)) acc) p.m
      (fun j' => ((List.range' 0 p.k).map fun i =>
        addTerm 0 (p.mulE i 0 (p.dot vs[i]! lam p.v)) 0 p.m j' +
        ((List.range' i (p.k - i)).map fun j =>
          addTerm 0 (p.mulE i j (if i = j then p.dot vs[i]! (vs.map (p.p1Times e))[i]! p.v
            else addInto (p.dot vs[i]! (vs.map (p.p1Times e))[j]! p.v) 0
              (p.dot vs[j]! (vs.map (p.p1Times e))[i]! p.v) 0 p.m)) 0 p.m j').sum).sum) :=
    AddsTerm.foldl _ fun _ _ => (AddsTerm.addInto _ _ (by omega)).comp
      (AddsTerm.foldl _ fun _ _ => AddsTerm.addInto _ _ (by omega))
  have hmap : ∀ i : Fin p.k, (vs.map (p.p1Times e))[i.val]! = p.p1Times e vs[i.val]! := by
    intro i
    have hi : i.val < vs.size := by rw [hvs]; exact i.isLt
    have hi' : i.val < (vs.map (p.p1Times e)).size := by simpa using hi
    rw [getElem!_pos (vs.map (p.p1Times e)) i.val hi', getElem!_pos vs i.val hi,
      Array.getElem_map]
  funext k
  rw [mvec, targetVector_eq_foldl, hadd.val_apply ht]
  simp only [sum_map_range'_zero, sum_map_range'_eq_sum_ite, Nat.zero_add, addTerm_zero,
    mvec_mulE_zero p hk, mvec_mulE, Pi.add_apply, whippedEval, linearTerm, Finset.sum_apply,
    Finset.sum_add_distrib]
  congr 1
  · simp only [mvec, Nat.zero_add]
  rw [add_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    (Finset.sum_congr rfl fun i _ => ?_)
  · by_cases hij : i ≤ j
    · have hij' : i.val ≤ j.val := hij
      by_cases heq : i = j
      · subst heq
        simp only [hij, hij', ↓reduceIte, hmap, mvec_dot_p1Times, eval_vinegarVector]
      · have heq' : i.val ≠ j.val := fun h => heq (Fin.ext h)
        simp only [hij, hij', heq, heq', ↓reduceIte, hmap]
        rw [mvec_addInto _ _ _ (size_dot ..), mvec_dot_p1Times, mvec_dot_p1Times,
          polar_vinegarVector]
        rfl
    · have hij' : ¬ i.val ≤ j.val := hij
      simp only [hij, hij', ↓reduceIte, Pi.zero_apply]
  · rw [mvec_dot_lam_vinegar]

/-- **The MAYO trapdoor on bytes**: if `x` solves the signer's linear system `A x = y`, the
signature points `(vᵢ + O xᵢ, xᵢ)` are a preimage of `t` under the whipped map plus the linear
term. -/
theorem whippedEval_signature_eq_of_dot_eq (e : Expanded) (hp2 : e.p2.size = p.v * p.o * p.m)
    (hk : 0 < p.k) (lam t : ByteArray) (ht : t.size = p.m) (vs : Array ByteArray)
    (hvs : vs.size = p.k) (x : ByteArray)
    (h : p.dot x (p.linearSystem e (p.lMat e) lam t vs).1 (p.k * p.o) =
      (p.linearSystem e (p.lMat e) lam t vs).2) :
    whippedEval (publicSystem (p.oMat e.o) (p.p1Mat e.p1) (p.p2Mat e.p2)) p.whipMap
        (fun i => signature (p.oMat e.o) (vecOf vs[i.val]! 0 p.v) (vecOf x (i.val * p.o) p.o)) +
      linearTerm (fun i => p.whipMap i ⟨0, hk⟩) (p.lamMat lam)
        (fun i => signature (p.oMat e.o) (vecOf vs[i.val]! 0 p.v) (vecOf x (i.val * p.o) p.o)) =
      p.mvec t 0 := by
  have hm := congrArg (p.mvec · 0) h
  simp only [linearSystem] at hm
  rw [mvec_dot_systemColumns p e hp2 hk, mvec_targetVector p e hk lam t ht vs hvs] at hm
  have hsub : ∀ a b : Fin p.m → K, a - b = a + b :=
    fun a b => funext fun k => CharTwo.sub_eq_add (a k) (b k)
  refine whippedEval_add_linearTerm_signature_eq _ _ _ _ _ _ _ _ _ ?_
  rw [hsub, hm]

end ParamSet

end MAYO
