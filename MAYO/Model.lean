/-
  assay-mayo - MAYO signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import MAYO.Sign
public import MAYO.FieldModel
public import Assay.Multivariate.Whipped
public import Assay.BinaryField.Words

/-!
# The arithmetic loops as field arithmetic (proofs)

The `m`-vector at an offset of a byte array is a vector over `GF(16)` (`mvec`); `d` elements at
an offset are a vector (`vecOf`). This file proves what the loops of signing and verification
compute on such vectors: `dot` is a linear combination of `m`-vectors (`mvec_dot`), `mulZ` is
the linear map `zMap` and `mulE i j` its power `whipMap i j` (`mvec_mulE`), whose exponents are
symmetric in `i` and `j` (`whipMap_comm`).
-/

@[expose] public section

namespace MAYO

open Assay Assay.Kat.Bytes Assay.Multivariate Matrix

/-- `d` elements of `x` from offset `off`, as a vector. -/
noncomputable def vecOf (x : ByteArray) (off d : Nat) : Fin d → K := fun i => val x[off + i.val]!

/-- The zero array has its length. -/
@[simp] theorem size_zeros (n : Nat) : (ByteArray.mk (Array.replicate n 0)).size = n :=
  Array.size_replicate

/-- An `axpy` into block `q'` of length `m` adds to position `q m + k` (`k < m`) only if
`q' = q`. -/
theorem axpyTerm_block {m k : Nat} (hk : k < m) (q q' : Nat) (c : UInt8) (x : ByteArray)
    (xOff : Nat) :
    axpyTerm (q' * m) c x xOff m (q * m + k) = if q' = q then val c * val x[xOff + k]! else 0 := by
  have key : ∀ q, axpyTerm (q * m) c x xOff m (q * m + k) = val c * val x[xOff + k]! := by
    intro q
    have hin : q * m ≤ q * m + k ∧ q * m + k < q * m + m := ⟨by omega, by omega⟩
    simp only [axpyTerm, hin, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  by_cases h : q' = q
  · simp [h, key]
  · have hc := (mem_block_iff hk q q').not.mpr h
    simp only [axpyTerm, hc, h, ↓reduceIte]

/-- An `addInto` into block `q'` of length `m` adds to position `q m + k` (`k < m`) only if
`q' = q`. -/
theorem addTerm_block {m k : Nat} (hk : k < m) (q q' : Nat) (x : ByteArray) (xOff : Nat) :
    addTerm (q' * m) x xOff m (q * m + k) = if q' = q then val x[xOff + k]! else 0 := by
  have key : ∀ q, addTerm (q * m) x xOff m (q * m + k) = val x[xOff + k]! := by
    intro q
    have hin : q * m ≤ q * m + k ∧ q * m + k < q * m + m := ⟨by omega, by omega⟩
    simp only [addTerm, hin, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  by_cases h : q' = q
  · simp [h, key]
  · have hc := (mem_block_iff hk q q').not.mpr h
    simp only [addTerm, hc, h, ↓reduceIte]

/-- A fold of `axpy` steps into blocks of length `m` within an accumulator of size `N` adds
their terms. -/
theorem val_foldl_axpy {β : Type*} (l : List β) (off : β → Nat) (c : β → UInt8)
    (x : β → ByteArray) (xOff : β → Nat) (m N : Nat) (hoff : ∀ b ∈ l, off b + m ≤ N)
    (acc : ByteArray) (hacc : acc.size = N) (j : Nat) :
    val (l.foldl (fun acc b => axpy acc (off b) (c b) (x b) (xOff b) m) acc)[j]! =
      val acc[j]! + (l.map fun b => axpyTerm (off b) (c b) (x b) (xOff b) m j).sum :=
  val_foldl_add (fun b acc => axpy acc (off b) (c b) (x b) (xOff b) m) _ N
    (fun _ _ => size_axpy ..) l
    (fun b hb acc h j => val_axpy _ _ _ _ _ _ (by rw [h]; exact hoff b hb) j) acc hacc j

/-- A fold of `addInto` steps into blocks of length `m` within an accumulator of size `N`
adds their terms. -/
theorem val_foldl_addInto {β : Type*} (l : List β) (off : β → Nat) (x : β → ByteArray)
    (xOff : β → Nat) (m N : Nat) (hoff : ∀ b ∈ l, off b + m ≤ N)
    (acc : ByteArray) (hacc : acc.size = N) (j : Nat) :
    val (l.foldl (fun acc b => addInto acc (off b) (x b) (xOff b) m) acc)[j]! =
      val acc[j]! + (l.map fun b => addTerm (off b) (x b) (xOff b) m j).sum :=
  val_foldl_add (fun b acc => addInto acc (off b) (x b) (xOff b) m) _ N
    (fun _ _ => size_addInto ..) l
    (fun b hb acc h j => val_addInto _ _ _ _ _ (by rw [h]; exact hoff b hb) j) acc hacc j

/-! ## Steps that add a term to every entry -/

/-- `f` keeps arrays of size `N` at size `N` and adds `G j` to entry `j`. -/
def AddsTerm (f : ByteArray → ByteArray) (N : Nat) (G : Nat → K) : Prop :=
  ∀ acc : ByteArray, acc.size = N →
    (f acc).size = N ∧ ∀ j : Nat, val (f acc)[j]! = val acc[j]! + G j

namespace AddsTerm

variable {N : Nat}

/-- The entry `j` of a step's output. -/
theorem val_apply {f : ByteArray → ByteArray} {G : Nat → K} (h : AddsTerm f N G)
    {acc : ByteArray} (hacc : acc.size = N) (j : Nat) : val (f acc)[j]! = val acc[j]! + G j :=
  (h acc hacc).2 j

/-- `axpy` into a slice within `N` adds `axpyTerm`. -/
theorem axpy {off len : Nat} (c : UInt8) (x : ByteArray) (xOff : Nat) (h : off + len ≤ N) :
    AddsTerm (fun acc => MAYO.axpy acc off c x xOff len) N (axpyTerm off c x xOff len) :=
  fun acc hacc => ⟨by rw [size_axpy, hacc], val_axpy _ _ _ _ _ _ (by omega)⟩

/-- `addInto` into a slice within `N` adds `addTerm`. -/
theorem addInto {off len : Nat} (x : ByteArray) (xOff : Nat) (h : off + len ≤ N) :
    AddsTerm (fun acc => MAYO.addInto acc off x xOff len) N (addTerm off x xOff len) :=
  fun acc hacc => ⟨by rw [size_addInto, hacc], val_addInto _ _ _ _ _ (by omega)⟩

/-- The identity adds zero. -/
theorem id : AddsTerm (fun acc => acc) N 0 := fun _ hacc => ⟨hacc, fun _ => (add_zero _).symm⟩

/-- Two steps add the sum of their terms. -/
theorem comp {f g : ByteArray → ByteArray} {F G : Nat → K} (hf : AddsTerm f N F)
    (hg : AddsTerm g N G) : AddsTerm (fun acc => g (f acc)) N (F + G) := by
  intro acc hacc
  obtain ⟨hs, hv⟩ := hf acc hacc
  obtain ⟨hs', hv'⟩ := hg _ hs
  exact ⟨hs', fun j => by rw [hv', hv, Pi.add_apply, add_assoc]⟩

/-- A conditional step adds its branch's term. -/
theorem ite {f g : ByteArray → ByteArray} {F G : Nat → K} (c : Prop) [Decidable c]
    (hf : AddsTerm f N F) (hg : AddsTerm g N G) :
    AddsTerm (fun acc => if c then f acc else g acc) N (if c then F else G) := by
  by_cases hc : c
  · simpa only [hc, ↓reduceIte] using hf
  · simpa only [hc, ↓reduceIte] using hg

/-- A fold of steps adds the sum of their terms. -/
theorem foldl {β : Type*} (l : List β) {step : β → ByteArray → ByteArray} {G : β → Nat → K}
    (h : ∀ b ∈ l, AddsTerm (step b) N (G b)) :
    AddsTerm (fun acc => l.foldl (fun acc b => step b acc) acc) N
      (fun j => (l.map (G · j)).sum) := by
  induction l with
  | nil => intro acc hacc; exact ⟨hacc, fun j => by simp⟩
  | cons b l ih =>
    intro acc hacc
    obtain ⟨hs, hv⟩ := h b (List.mem_cons_self ..) acc hacc
    obtain ⟨hs', hv'⟩ := ih (fun b' hb' => h b' (List.mem_cons_of_mem _ hb')) _ hs
    refine ⟨hs', fun j => ?_⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons] at hv' ⊢
    rw [hv', hv, add_assoc]

end AddsTerm

/-- `f` keeps arrays of size `N` at size `N`, and their entries reduced. -/
def KeepsReduced (f : ByteArray → ByteArray) (N : Nat) : Prop :=
  ∀ acc : ByteArray, acc.size = N → (∀ j : Nat, Reduced acc[j]!) →
    (f acc).size = N ∧ ∀ j : Nat, Reduced (f acc)[j]!

namespace KeepsReduced

variable {N : Nat}

/-- `axpy` into a slice within `N` keeps entries reduced. -/
theorem axpy {off len : Nat} (c : UInt8) (x : ByteArray) (xOff : Nat) (h : off + len ≤ N) :
    KeepsReduced (fun acc => MAYO.axpy acc off c x xOff len) N :=
  fun acc hacc hr =>
    ⟨by rw [size_axpy, hacc], fun j => reduced_axpy _ _ _ _ _ _ (by omega) j (hr j)⟩

/-- `addInto` of reduced entries into a slice within `N` keeps entries reduced. -/
theorem addInto {off len : Nat} (x : ByteArray) (xOff : Nat) (h : off + len ≤ N)
    (hx : ∀ i < len, Reduced x[xOff + i]!) :
    KeepsReduced (fun acc => MAYO.addInto acc off x xOff len) N :=
  fun acc hacc hr => ⟨by rw [size_addInto, hacc],
    fun j => reduced_addInto _ _ _ _ _ (by omega) j (hr j) hx⟩

/-- Two steps keep entries reduced. -/
theorem comp {f g : ByteArray → ByteArray} (hf : KeepsReduced f N) (hg : KeepsReduced g N) :
    KeepsReduced (fun acc => g (f acc)) N := by
  intro acc hacc hr
  obtain ⟨hs, hv⟩ := hf acc hacc hr
  exact hg _ hs hv

/-- A conditional step keeps entries reduced. -/
theorem ite {f g : ByteArray → ByteArray} (c : Prop) [Decidable c] (hf : KeepsReduced f N)
    (hg : KeepsReduced g N) : KeepsReduced (fun acc => if c then f acc else g acc) N := by
  by_cases hc : c
  · simpa only [hc, ↓reduceIte] using hf
  · simpa only [hc, ↓reduceIte] using hg

/-- A fold of steps keeps entries reduced. -/
theorem foldl {β : Type*} (l : List β) {step : β → ByteArray → ByteArray}
    (h : ∀ b ∈ l, KeepsReduced (step b) N) :
    KeepsReduced (fun acc => l.foldl (fun acc b => step b acc) acc) N := by
  induction l with
  | nil => intro acc hacc hr; exact ⟨hacc, hr⟩
  | cons b l ih =>
    intro acc hacc hr
    obtain ⟨hs, hv⟩ := h b (List.mem_cons_self ..) acc hacc hr
    exact ih (fun b' hb' => h b' (List.mem_cons_of_mem _ hb')) _ hs hv

end KeepsReduced

namespace ParamSet

variable (p : ParamSet)

/-- The `m`-vector of `b` at offset `off`. -/
noncomputable def mvec (b : ByteArray) (off : Nat) : Fin p.m → K := fun k => val b[off + k.val]!

/-- `dot` as a fold. -/
theorem dot_eq_foldl (x w : ByteArray) (len : Nat) : p.dot x w len =
    (List.range' 0 len).foldl (fun acc r => axpy acc 0 x[r]! w (r * p.m) p.m)
      (ByteArray.mk (Array.replicate p.m 0)) := by
  simp [dot, Std.Legacy.Range.forIn_eq_forIn_range', Id.run, List.forIn_pure_yield_eq_foldl]
  rfl

/-- `dot` returns an `m`-vector. -/
@[simp] theorem size_dot (x w : ByteArray) (len : Nat) : (p.dot x w len).size = p.m := by
  rw [dot_eq_foldl, size_foldl_of_size (fun r acc => axpy acc 0 x[r]! w (r * p.m) p.m)
    (fun _ _ => size_axpy ..)]
  exact size_zeros _

/-- **`dot` is a linear combination**: `Σ_{r < len} x[r] w_r` for the `m`-vectors `w_r`. -/
theorem mvec_dot (x w : ByteArray) (len : Nat) :
    p.mvec (p.dot x w len) 0 = ∑ r : Fin len, val x[r.val]! • p.mvec w (r.val * p.m) := by
  funext k
  simp only [mvec, Nat.zero_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [dot_eq_foldl, val_foldl_axpy _ (fun _ => 0) _ _ _ p.m p.m (fun _ _ => by omega) _
    (size_zeros _), getElem!_replicate_zero, val_zero, zero_add, sum_map_range'_zero]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold axpyTerm
  have hk : 0 ≤ k.val ∧ k.val < 0 + p.m := ⟨Nat.zero_le _, by simp⟩
  simp only [hk, and_self, ↓reduceIte, Nat.sub_zero]

/-- The entries of `dot` are reduced. -/
theorem reduced_dot (x w : ByteArray) (len j : Nat) : Reduced (p.dot x w len)[j]! := by
  rw [dot_eq_foldl]
  exact reduced_foldl (fun r acc => axpy acc 0 x[r]! w (r * p.m) p.m) p.m
    (fun _ _ => size_axpy ..) _
    (fun _ _ acc h hr j => reduced_axpy _ _ _ _ _ _ (by omega) j (hr j)) _ (size_zeros _)
    (reduced_replicate_zero _) j

/-- Multiplication by `z` in `R = GF(16)[z]/(f)`, coordinate `c`: the coefficient below plus
`c_c` times the top coefficient (`c < 4`). -/
noncomputable def zFun (u : Fin p.m → K) (c : Fin p.m) : K :=
  (if h : c.val = 0 then 0 else u ⟨c.val - 1, by have := c.isLt; omega⟩) +
    (if c.val < 4 then val (fTail p.m)[c.val]! * u ⟨p.m - 1, by have := c.isLt; omega⟩ else 0)

/-- Multiplication by `z` in `R = GF(16)[z]/(f)`, a linear map. -/
noncomputable def zMap : (Fin p.m → K) →ₗ[K] (Fin p.m → K) where
  toFun := p.zFun
  map_add' u u' := by
    funext c
    simp only [zFun, Pi.add_apply]
    split_ifs <;> ring
  map_smul' a u := by
    funext c
    simp only [zFun, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- `mulZ` returns an `m`-vector. -/
@[simp] theorem size_mulZ (u : ByteArray) : (p.mulZ u).size = p.m := by
  unfold mulZ
  exact Array.size_ofFn

/-- Entry `c < m` of `mulZ`. -/
theorem getElem!_mulZ (u : ByteArray) {c : Nat} (hc : c < p.m) :
    (p.mulZ u)[c]! = (if c = 0 then 0 else u[c - 1]!) ^^^
      (if c < 4 then gmul u[p.m - 1]! (fTail p.m)[c]! else 0) := by
  unfold mulZ
  rw [getElem!_mk_ofFn _ _ hc]

/-- **`mulZ` multiplies by `z`.** -/
theorem mvec_mulZ (u : ByteArray) : p.mvec (p.mulZ u) 0 = p.zMap (p.mvec u 0) := by
  funext c
  simp only [mvec, Nat.zero_add, zMap, zFun, LinearMap.coe_mk, AddHom.coe_mk]
  rw [getElem!_mulZ _ _ c.isLt, val_xor]
  congr 1
  · split_ifs <;> simp
  · split_ifs
    · rw [val_gmul, mul_comm]
    · rfl

/-- The entries of `mulZ` are reduced if those of its input are. -/
theorem reduced_mulZ (u : ByteArray) (hu : ∀ j : Nat, Reduced u[j]!) (j : Nat) :
    Reduced (p.mulZ u)[j]! := by
  by_cases hj : j < p.m
  · rw [getElem!_mulZ _ _ hj]
    refine Reduced.xor ?_ ?_
    · split_ifs
      · exact reduced_zero
      · exact hu _
    · split_ifs
      · exact reduced_gmul _ _
      · exact reduced_zero
  · rw [getElem!_neg _ _ (by simpa using hj)]
    exact reduced_zero

/-- The linear map `E_{ij}`: multiplication by `z^{Z[i, j]}`. -/
noncomputable def whipMap (i j : Fin p.k) : (Fin p.m → K) →ₗ[K] (Fin p.m → K) :=
  p.zMap ^ whipExponent p.k i j

/-- The exponents of the whipping schedule are symmetric, so `E_{ij} = E_{ji}`. -/
theorem whipMap_comm (i j : Fin p.k) : p.whipMap i j = p.whipMap j i := by
  simp only [whipMap, whipExponent, max_comm, min_comm]

/-- `mulZPow` keeps the size `m` for `e > 0`, and the input for `e = 0`. -/
theorem size_mulZPow (e : Nat) (u : ByteArray) (hu : u.size = p.m) :
    (p.mulZPow e u).size = p.m := by
  unfold mulZPow
  induction e with
  | zero => exact hu
  | succ e _ => rw [Function.iterate_succ_apply', size_mulZ]

/-- **`mulZPow` multiplies by `z^e`.** -/
theorem mvec_mulZPow (e : Nat) (u : ByteArray) :
    p.mvec (p.mulZPow e u) 0 = (p.zMap ^ e) (p.mvec u 0) := by
  rw [pow_apply_eq_iterate]
  unfold mulZPow
  induction e with
  | zero => rfl
  | succ e ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mvec_mulZ, ih]

/-- **`mulE i j` applies `E_{ij}`.** -/
theorem mvec_mulE (i j : Fin p.k) (u : ByteArray) :
    p.mvec (p.mulE i j u) 0 = p.whipMap i j (p.mvec u 0) :=
  p.mvec_mulZPow _ u

/-- The entries of `mulZPow` are reduced if those of its input are. -/
theorem reduced_mulZPow (e : Nat) (u : ByteArray) (hu : ∀ j : Nat, Reduced u[j]!) (j : Nat) :
    Reduced (p.mulZPow e u)[j]! := by
  unfold mulZPow
  induction e generalizing j with
  | zero => exact hu j
  | succ e ih => rw [Function.iterate_succ_apply']; exact p.reduced_mulZ _ ih j

/-! ## The key's matrices -/

/-- Coordinate `k` of `P₁`, the upper-triangular `(n - o) × (n - o)` matrix stored entry by
entry (entry `(i, j)`, `i ≤ j`, at `triIndex v i j · m`). -/
noncomputable def p1Mat (p1 : ByteArray) (k : Fin p.m) : Matrix (Fin p.v) (Fin p.v) K :=
  fun i j => if i ≤ j then val p1[triIndex p.v i j * p.m + k]! else 0

/-- Coordinate `k` of `P₂`, the `(n - o) × o` matrix stored entry by entry (entry `(i, j)` at
`(i o + j) · m`). -/
noncomputable def p2Mat (p2 : ByteArray) (k : Fin p.m) : Matrix (Fin p.v) (Fin p.o) K :=
  fun i j => val p2[(i.val * p.o + j) * p.m + k]!

/-- Coordinate `k` of `P₃`, the upper-triangular `o × o` matrix stored entry by entry (entry
`(a, b)`, `a ≤ b`, at `triIndex o a b · m`). -/
noncomputable def p3Mat (p3 : ByteArray) (k : Fin p.m) : Matrix (Fin p.o) (Fin p.o) K :=
  fun a b => if a ≤ b then val p3[triIndex p.o a b * p.m + k]! else 0

/-- The secret matrix `O`, `(n - o) × o`, row by row. -/
noncomputable def oMat (o : ByteArray) : Matrix (Fin p.v) (Fin p.o) K :=
  fun i j => val o[i.val * p.o + j]!

/-- `p1Times` as nested folds. -/
theorem p1Times_eq_foldl (e : Expanded) (x : ByteArray) : p.p1Times e x =
    (List.range' 0 p.v).foldl (fun acc r => (List.range' r (p.v - r)).foldl (fun acc c =>
      axpy acc (r * p.m) x[c]! e.p1 (triIndex p.v r c * p.m) p.m) acc)
      (ByteArray.mk (Array.replicate (p.v * p.m) 0)) := by
  simp [p1Times, Std.Legacy.Range.forIn_eq_forIn_range', Id.run, List.forIn_pure_yield_eq_foldl]
  rfl

/-- `p1Times`'s loops add one `axpy` term per pair `r ≤ c`. -/
theorem addsTerm_p1Times (e : Expanded) (x : ByteArray) :
    AddsTerm (fun acc => (List.range' 0 p.v).foldl (fun acc r =>
      (List.range' r (p.v - r)).foldl (fun acc c =>
        axpy acc (r * p.m) x[c]! e.p1 (triIndex p.v r c * p.m) p.m) acc) acc) (p.v * p.m)
      (fun j => ((List.range' 0 p.v).map fun r => ((List.range' r (p.v - r)).map fun c =>
        axpyTerm (r * p.m) x[c]! e.p1 (triIndex p.v r c * p.m) p.m j).sum).sum) :=
  AddsTerm.foldl _ fun r hr => AddsTerm.foldl _ fun _ _ =>
    AddsTerm.axpy _ _ _ (block_end_le (by simp at hr; omega))

/-- **`p1Times` computes `P₁ₖ x`**, row by row. -/
theorem mvec_p1Times (e : Expanded) (x : ByteArray) (r : Fin p.v) :
    p.mvec (p.p1Times e x) (r.val * p.m) = fun k => (p.p1Mat e.p1 k *ᵥ vecOf x 0 p.v) r := by
  -- Of the outer loop only row `r` writes block `r`; the inner sum is over `c ≥ r`.
  funext k
  simp only [mvec]
  rw [p1Times_eq_foldl, (p.addsTerm_p1Times e x).val_apply (size_zeros _),
    getElem!_replicate_zero, val_zero, zero_add, sum_map_range'_zero]
  rw [Finset.sum_eq_single r]
  · simp only [axpyTerm_block k.isLt, ↓reduceIte, sum_map_range'_eq_sum_ite, mulVec, dotProduct,
      p1Mat, vecOf, Nat.zero_add]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Fin.le_def]
    split_ifs <;> ring
  · intro r' _ hr'
    have h : r'.val ≠ r.val := fun h => hr' (Fin.ext h)
    simp [axpyTerm_block k.isLt, h]
  · simp

/-- `p1Times` keeps its entries reduced. -/
theorem reduced_p1Times (e : Expanded) (x : ByteArray) (j : Nat) :
    Reduced (p.p1Times e x)[j]! := by
  rw [p1Times_eq_foldl]
  exact ((KeepsReduced.foldl _ fun r hr => KeepsReduced.foldl _ fun _ _ =>
    KeepsReduced.axpy _ _ _ (block_end_le (by simp at hr; omega))) _ (size_zeros _)
    (reduced_replicate_zero _)).2 j

/-- The size of `p1Times`. -/
theorem size_p1Times (e : Expanded) (x : ByteArray) : (p.p1Times e x).size = p.v * p.m := by
  rw [p1Times_eq_foldl]
  exact ((p.addsTerm_p1Times e x) _ (size_zeros _)).1

/-- `lMat` as nested folds. -/
theorem lMat_eq_foldl (e : Expanded) : p.lMat e =
    (List.range' 0 p.v).foldl (fun acc a => (List.range' (a + 1) (p.v - (a + 1))).foldl
      (fun acc b => (List.range' 0 p.o).foldl (fun acc c =>
        axpy (axpy acc ((a * p.o + c) * p.m) e.o[b * p.o + c]! e.p1 (triIndex p.v a b * p.m) p.m)
          ((b * p.o + c) * p.m) e.o[a * p.o + c]! e.p1 (triIndex p.v a b * p.m) p.m) acc) acc)
      e.p2 := by
  simp [lMat, Std.Legacy.Range.forIn_eq_forIn_range', Id.run, List.forIn_pure_yield_eq_foldl]
  rfl

/-- `lMat`'s loops add two `axpy` terms per triple `a < b`, `c`. -/
theorem addsTerm_lMat (e : Expanded) :
    AddsTerm (fun acc => (List.range' 0 p.v).foldl (fun acc a =>
      (List.range' (a + 1) (p.v - (a + 1))).foldl (fun acc b => (List.range' 0 p.o).foldl
        (fun acc c => axpy (axpy acc ((a * p.o + c) * p.m) e.o[b * p.o + c]! e.p1
          (triIndex p.v a b * p.m) p.m) ((b * p.o + c) * p.m) e.o[a * p.o + c]! e.p1
          (triIndex p.v a b * p.m) p.m) acc) acc) acc) (p.v * p.o * p.m)
      (fun j => ((List.range' 0 p.v).map fun a => ((List.range' (a + 1) (p.v - (a + 1))).map
        fun b => ((List.range' 0 p.o).map fun c =>
          axpyTerm ((a * p.o + c) * p.m) e.o[b * p.o + c]! e.p1 (triIndex p.v a b * p.m) p.m j +
          axpyTerm ((b * p.o + c) * p.m) e.o[a * p.o + c]! e.p1 (triIndex p.v a b * p.m) p.m j
          ).sum).sum).sum) :=
  AddsTerm.foldl _ fun a ha => AddsTerm.foldl _ fun b hb => AddsTerm.foldl _ fun c hc =>
    (AddsTerm.axpy _ _ _ (block_end_le (mul_add_lt_mul (by simp at ha; omega)
      (by simp at hc; omega)))).comp
    (AddsTerm.axpy _ _ _ (block_end_le (mul_add_lt_mul (by simp at hb; omega)
      (by simp at hc; omega))))

/-- Row-by-row positions `i o + j` (`j < o`) determine the row and the column. -/
theorem row_index_eq_iff (i i' : Nat) (j j' : Fin p.o) :
    i' * p.o + j'.val = i * p.o + j.val ↔ i' = i ∧ j' = j :=
  ⟨fun h => let h' := mul_add_inj j'.isLt j.isLt h; ⟨h'.1, Fin.ext h'.2⟩,
    fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

/-- **`lMat` computes `Sₖ = (P₁ₖ + P₁ₖᵀ) O + P₂ₖ`**, the matrices of the signing system. -/
theorem val_lMat (e : Expanded) (hp2 : e.p2.size = p.v * p.o * p.m) (a : Fin p.v) (c : Fin p.o)
    (k : Fin p.m) :
    val (p.lMat e)[(a.val * p.o + c) * p.m + k]! =
      signMatrix (p.oMat e.o) (p.p1Mat e.p1) (p.p2Mat e.p2) k a c := by
  -- The writes into block `(a, c)` are those of the pairs `(a, b)`, `b > a`, and `(b, a)`,
  -- `b < a`; the diagonal of `(P₁ + P₁ᵀ) O` is twice `P₁[a, a] O[a, c]`, zero.
  rw [lMat_eq_foldl, (p.addsTerm_lMat e).val_apply hp2]
  simp only [axpyTerm_block k.isLt, sum_map_range'_zero, sum_map_range'_eq_sum_ite,
    List.sum_map_add]
  simp only [row_index_eq_iff, ite_and, Fin.val_inj, Finset.sum_ite_irrel, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero]
  set O := e.o
  set P := e.p1
  have h1 : (∑ x : Fin p.v, ∑ x_1 : Fin p.v, if x.val + 1 ≤ x_1.val then
      (if x = a then val O[x_1.val * p.o + c]! * val P[triIndex p.v x x_1 * p.m + k]! else 0)
      else 0) = ∑ b : Fin p.v, if a.val < b.val then
        val O[b.val * p.o + c]! * val P[triIndex p.v a b * p.m + k]! else 0 := by
    rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : a.val < b.val
    · simp [hb, Nat.succ_le_of_lt hb]
    · simp [hb, show ¬ a.val + 1 ≤ b.val by omega]
  have h2 : (∑ x : Fin p.v, ∑ x_1 : Fin p.v, if x.val + 1 ≤ x_1.val then
      (if x_1 = a then val O[x.val * p.o + c]! * val P[triIndex p.v x x_1 * p.m + k]! else 0)
      else 0) = ∑ b : Fin p.v, if b.val < a.val then
        val O[b.val * p.o + c]! * val P[triIndex p.v b a * p.m + k]! else 0 := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
    by_cases hb : b.val < a.val
    · simp [hb, Nat.succ_le_of_lt hb]
    · simp [hb, show ¬ b.val + 1 ≤ a.val by omega]
  rw [h1, h2, ← Finset.sum_add_distrib, add_comm]
  simp only [signMatrix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, p1Mat,
    oMat, p2Mat]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases lt_trichotomy a.val b.val with h | h | h
  · have h' : ¬ b ≤ a := fun hle => absurd (Fin.le_def.mp hle) (by omega)
    simp [h, not_lt.mpr h.le, Fin.le_def.mpr h.le, h', mul_comm]
  · have hab : a = b := Fin.ext h
    subst hab
    simp only [lt_irrefl, ↓reduceIte, le_refl, CharTwo.add_self_eq_zero, zero_mul]
  · have h' : ¬ a ≤ b := fun hle => absurd (Fin.le_def.mp hle) (by omega)
    simp [h, not_lt.mpr h.le, Fin.le_def.mpr h.le, h', mul_comm]

end ParamSet

end MAYO
