/-
  assay-mayo - MAYO signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import MAYO.Field
public import Assay.BinaryField.Algebra

/-!
# `GF(16)` on bytes as field arithmetic (proofs)

A byte `b` below `16` stands for the element `val b` of `F₂[x] / (x⁴ + x + 1)`, Assay's quotient
ring of `field4` (`Assay.BinaryField.elem`). XOR of bytes is addition (`val_xor`), the product
table computes the product of reduced bytes (`val_gmul`), and the slice loops `axpy` and
`addInto` change only their slice, adding a multiple of a vector (`val_axpy`, `val_addInto`).
Reduced bytes stay reduced under XOR and the table (`Reduced`).
-/

@[expose] public section

namespace MAYO

open Assay Assay.Kat.Bytes

/-- The field `GF(16)`, Assay's quotient ring of `field4`. -/
abbrev K : Type := AdjoinRoot BinaryField.field4.modulus

instance : Fact (Irreducible BinaryField.field4.modulus) := ⟨BinaryField.irreducible_field4⟩

/-- `GF(16)` has characteristic two. -/
instance : CharP K 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2

/-- The element a byte stands for: its low nibble. -/
noncomputable def val (b : UInt8) : K := BinaryField.field4.elem (b.toNat % 16)

/-- A byte below `16`: one element of `GF(16)`. -/
def Reduced (b : UInt8) : Prop := b.toNat < 16

/-- XOR of bytes is addition. -/
theorem val_xor (a b : UInt8) : val (a ^^^ b) = val a + val b := by
  simp only [val, UInt8.toNat_xor]
  rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.xor_mod_two_pow, BinaryField.elem_xor]

/-- The zero byte is zero. -/
@[simp] theorem val_zero : val 0 = 0 := by
  simp [val, BinaryField.elem_zero]

/-- The low nibble stands for the same element. -/
@[simp] theorem val_and_15 (b : UInt8) : val (b &&& 15) = val b := by
  simp only [val, UInt8.toNat_and]
  congr 1
  rw [show (UInt8.toNat 15) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

/-- Two reduced bytes standing for the same element are equal. -/
theorem eq_of_val_eq {a b : UInt8} (ha : Reduced a) (hb : Reduced b) (h : val a = val b) :
    a = b := by
  unfold Reduced at ha hb
  unfold val at h
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact UInt8.toNat_inj.mp (BinaryField.field4.elem_inj BinaryField.field4_wellFormed ha hb h)

/-- XOR keeps bytes reduced. -/
theorem Reduced.xor {a b : UInt8} (ha : Reduced a) (hb : Reduced b) : Reduced (a ^^^ b) := by
  unfold Reduced at *
  rw [UInt8.toNat_xor]
  exact Nat.xor_lt_two_pow (n := 4) ha hb

/-- The zero byte is reduced. -/
theorem reduced_zero : Reduced 0 := by unfold Reduced; decide

/-- The low nibble is reduced. -/
theorem reduced_and_15 (b : UInt8) : Reduced (b &&& 15) := by
  unfold Reduced
  rw [UInt8.toNat_and]
  exact lt_of_le_of_lt Nat.and_le_right (by decide)

/-- Products in `GF(16)` are below `16`. -/
theorem mul_lt_16 (a b : Nat) : BinaryField.field4.mul a b < 16 :=
  BinaryField.field4.mul_lt BinaryField.field4_wellFormed a b

/-- Entry `16 a + b` of the table, for `a, b < 16`. -/
theorem getElem!_mulTable {a b : Nat} (ha : a < 16) (hb : b < 16) :
    mulTable[16 * a + b]! = (BinaryField.field4.mul a b).toUInt8 := by
  have hi : 16 * a + b < 256 := by omega
  rw [mulTable, getElem!_mk_ofFn _ _ hi]
  dsimp only
  congr 2 <;> omega

/-- The entries of the table below `16 · 16` are reduced. -/
theorem reduced_getElem!_mulTable {a b : Nat} (ha : a < 16) (hb : b < 16) :
    Reduced mulTable[16 * a + b]! := by
  unfold Reduced
  simp only [getElem!_mulTable ha hb, UInt8.toNat_ofNat']
  exact lt_of_le_of_lt (Nat.mod_le _ _) (mul_lt_16 _ _)

/-- Entry `16 a + b` of the table stands for the product. -/
theorem val_getElem!_mulTable {a b : Nat} (ha : a < 16) (hb : b < 16) :
    val mulTable[16 * a + b]! = BinaryField.field4.elem a * BinaryField.field4.elem b := by
  unfold val
  simp only [getElem!_mulTable ha hb, UInt8.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (lt_trans (mul_lt_16 _ _) (by norm_num)),
    Nat.mod_eq_of_lt (mul_lt_16 _ _)]
  exact BinaryField.elem_mul _ BinaryField.field4_wellFormed _ _

/-- The low nibble of a byte. -/
theorem toNat_and_15_lt (b : UInt8) : (b &&& 15).toNat < 16 := by
  rw [UInt8.toNat_and]
  exact lt_of_le_of_lt Nat.and_le_right (by decide)

/-- The low nibble's value. -/
theorem toNat_and_15 (b : UInt8) : (b &&& 15).toNat = b.toNat % 16 := by
  rw [UInt8.toNat_and, show (UInt8.toNat 15) = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- Products are reduced. -/
theorem reduced_gmul (a b : UInt8) : Reduced (gmul a b) := by
  unfold gmul
  exact reduced_getElem!_mulTable (toNat_and_15_lt a) (toNat_and_15_lt b)

/-- **The product table computes the product.** -/
theorem val_gmul (a b : UInt8) : val (gmul a b) = val a * val b := by
  unfold gmul
  rw [val_getElem!_mulTable (toNat_and_15_lt a) (toNat_and_15_lt b), toNat_and_15,
    toNat_and_15]
  rfl

/-- `axpy` keeps the size. -/
@[simp] theorem size_axpy (acc : ByteArray) (accOff : Nat) (c : UInt8) (x : ByteArray)
    (xOff len : Nat) : (axpy acc accOff c x xOff len).size = acc.size := by
  unfold axpy; dsimp only; split <;> simp

/-- What `axpy` adds to entry `j`: `c · x[xOff + (j - off)]` inside the slice, zero outside. -/
noncomputable def axpyTerm (off : Nat) (c : UInt8) (x : ByteArray) (xOff len j : Nat) : K :=
  if off ≤ j ∧ j < off + len then val c * val x[xOff + (j - off)]! else 0

/-- **`axpy` adds `c` times the vector** to its slice. -/
theorem val_axpy (acc : ByteArray) (off : Nat) (c : UInt8) (x : ByteArray) (xOff len : Nat)
    (h : off + len ≤ acc.size) (j : Nat) :
    val (axpy acc off c x xOff len)[j]! = val acc[j]! + axpyTerm off c x xOff len j := by
  -- A zero low nibble leaves the array; otherwise each entry of the slice gains a product.
  unfold axpy axpyTerm
  dsimp only
  by_cases hc : c &&& 15 = 0
  · have hv : val c = 0 := by rw [← val_and_15, hc, val_zero]
    simp only [hc, beq_self_eq_true, ↓reduceIte, hv, zero_mul, ite_self, add_zero]
  · simp only [beq_iff_eq, hc, ↓reduceIte]
    rw [getElem!_pointwise _ _ _ _ h]
    split
    · rw [val_xor, val_getElem!_mulTable (toNat_and_15_lt c) (toNat_and_15_lt _), toNat_and_15,
        toNat_and_15]
      rfl
    · rw [add_zero]

/-- `axpy` keeps entries reduced. -/
theorem reduced_axpy (acc : ByteArray) (off : Nat) (c : UInt8) (x : ByteArray) (xOff len : Nat)
    (h : off + len ≤ acc.size) (j : Nat) (hj : Reduced acc[j]!) :
    Reduced (axpy acc off c x xOff len)[j]! := by
  unfold axpy
  dsimp only
  split
  · exact hj
  · rw [getElem!_pointwise _ _ _ _ h]
    split
    · exact hj.xor (reduced_getElem!_mulTable (toNat_and_15_lt _) (toNat_and_15_lt _))
    · exact hj

/-- `addInto` keeps the size. -/
@[simp] theorem size_addInto (acc : ByteArray) (accOff : Nat) (x : ByteArray) (xOff len : Nat) :
    (addInto acc accOff x xOff len).size = acc.size := by
  simp [addInto]

/-- What `addInto` adds to entry `j`: `x[xOff + (j - off)]` inside the slice, zero outside. -/
noncomputable def addTerm (off : Nat) (x : ByteArray) (xOff len j : Nat) : K :=
  if off ≤ j ∧ j < off + len then val x[xOff + (j - off)]! else 0

/-- **`addInto` adds the vector** to its slice. -/
theorem val_addInto (acc : ByteArray) (off : Nat) (x : ByteArray) (xOff len : Nat)
    (h : off + len ≤ acc.size) (j : Nat) :
    val (addInto acc off x xOff len)[j]! = val acc[j]! + addTerm off x xOff len j := by
  rw [addInto, getElem!_pointwise _ _ _ _ h, addTerm]
  split
  · exact val_xor _ _
  · rw [add_zero]

/-- `addInto` keeps entries reduced if it adds reduced entries. -/
theorem reduced_addInto (acc : ByteArray) (off : Nat) (x : ByteArray) (xOff len : Nat)
    (h : off + len ≤ acc.size) (j : Nat) (hj : Reduced acc[j]!)
    (hx : ∀ i < len, Reduced x[xOff + i]!) :
    Reduced (addInto acc off x xOff len)[j]! := by
  rw [addInto, getElem!_pointwise _ _ _ _ h]
  split
  · exact hj.xor (hx _ (by omega))
  · exact hj

/-- **A fold of steps that each add a term adds their sum.** If step `b` keeps the size and,
on accumulators of size `N`, for every `b ∈ l`, adds `G b j` to entry `j`, the fold adds
`∑_{b ∈ l} G b j`. -/
theorem val_foldl_add {β : Type*} (step : β → ByteArray → ByteArray) (G : β → Nat → K)
    (N : Nat) (hsize : ∀ b acc, (step b acc).size = acc.size) (l : List β)
    (hstep : ∀ b ∈ l, ∀ acc, acc.size = N → ∀ j, val (step b acc)[j]! = val acc[j]! + G b j)
    (acc : ByteArray) (hacc : acc.size = N) (j : Nat) :
    val (l.foldl (fun a b => step b a) acc)[j]! = val acc[j]! + (l.map (G · j)).sum := by
  -- Induction on the list, the accumulator generalized; each step keeps the size `N`.
  induction l generalizing acc with
  | nil => simp
  | cons b l ih =>
    rw [List.foldl_cons, ih (fun b' hb' => hstep b' (List.mem_cons_of_mem _ hb'))
      _ (by rw [hsize, hacc]), hstep b (List.mem_cons_self ..) acc hacc, List.map_cons,
      List.sum_cons, add_assoc]

/-- A fold of XORs of bytes adds their elements. -/
theorem val_foldl_xor {β : Type*} (g : β → UInt8) (l : List β) (init : UInt8) :
    val (l.foldl (fun acc b => acc ^^^ g b) init) = val init + (l.map (val ∘ g)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons b l ih => rw [List.foldl_cons, ih, val_xor, List.map_cons, List.sum_cons, add_assoc]; rfl

/-- A fold of XORs with products keeps a reduced byte reduced. -/
theorem reduced_foldl_xor_gmul {β : Type*} (a b : β → UInt8) (l : List β) (init : UInt8)
    (h : Reduced init) : Reduced (l.foldl (fun acc c => acc ^^^ gmul (a c) (b c)) init) := by
  induction l generalizing init with
  | nil => exact h
  | cons c l ih => exact ih _ (h.xor (reduced_gmul _ _))

/-- Entries of a fold of size-preserving steps that keep entries reduced stay reduced. -/
theorem reduced_foldl {β : Type*} (step : β → ByteArray → ByteArray) (N : Nat)
    (hsize : ∀ b acc, (step b acc).size = acc.size) (l : List β)
    (hstep : ∀ b ∈ l, ∀ acc, acc.size = N → (∀ j : Nat, Reduced acc[j]!) →
      ∀ j : Nat, Reduced (step b acc)[j]!)
    (acc : ByteArray) (hacc : acc.size = N) (h : ∀ j : Nat, Reduced acc[j]!) (j : Nat) :
    Reduced (l.foldl (fun a b => step b a) acc)[j]! := by
  have := foldl_invariant (fun a => a.size = N ∧ ∀ j : Nat, Reduced a[j]!) step l
    (fun b hb a ha => ⟨by rw [hsize, ha.1], hstep b hb a ha.1 ha.2⟩) acc ⟨hacc, h⟩
  exact this.2 j

/-- The zero array's entries are reduced. -/
theorem reduced_replicate_zero (n j : Nat) : Reduced (ByteArray.mk (Array.replicate n 0))[j]! := by
  rw [getElem!_replicate_zero]; exact reduced_zero

end MAYO
