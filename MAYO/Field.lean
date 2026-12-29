/-
  assay-mayo - MAYO signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import Assay.BinaryField.Moduli
public import Assay.Kat.Bytes

/-!
# The field `GF(16)` on bytes

MAYO works over `GF(16) = F₂[x]/(x⁴ + x + 1)`, Assay's `BinaryField.field4`. The executable
model stores one element per byte; byte strings of the reference hold two elements per byte,
low nibble first (`decode` and `encode` in the reference's `mayo.c`). A batch of `m` matrices,
as the reference stores `P₁`, `P₂` and `P₃`, is a sequence of entries, each the vector of its
`m` coordinates, so one entry is `m` consecutive elements.
-/

@[expose] public section

namespace MAYO

open Assay.Kat.Bytes

/-- The product table of `GF(16)`: entry `16 a + b` is Assay's product `a · b`. -/
def mulTable : ByteArray :=
  ⟨Array.ofFn (n := 256) fun i =>
    (Assay.BinaryField.field4.mul (i.val / 16) (i.val % 16)).toUInt8⟩

/-- The product of two elements, by the table; each byte is read by its low nibble, so the
product of any two bytes is the product of the elements they stand for. -/
@[inline] def gmul (a b : UInt8) : UInt8 := mulTable[16 * (a &&& 15).toNat + (b &&& 15).toNat]!

/-- The first `n` elements of a byte string, low nibble first (the reference's `decode`). -/
def decode (b : ByteArray) (n : Nat) : ByteArray :=
  ⟨Array.ofFn (n := n) fun j =>
    if j.val % 2 = 0 then b[j.val / 2]! &&& 0xf else b[j.val / 2]! >>> 4⟩

/-- Elements, one per byte, as a byte string, two per byte low nibble first, the last byte's
high nibble zero when the count is odd (the reference's `encode`, which takes elements below
`16`; each byte is read here by its low nibble). -/
def encode (e : ByteArray) : ByteArray :=
  ⟨Array.ofFn (n := (e.size + 1) / 2) fun i =>
    (e[2 * i.val]! &&& (15 : UInt8)) ||| (((e[2 * i.val + 1]?).getD 0 &&& (15 : UInt8)) <<< 4)⟩

/-- Add `c · x[xOff, xOff + len)` into `acc[accOff, accOff + len)` (bytes read by their low
nibble, as in `gmul`). -/
@[inline] def axpy (acc : ByteArray) (accOff : Nat) (c : UInt8) (x : ByteArray)
    (xOff len : Nat) : ByteArray :=
  let c := c &&& 15
  if c == 0 then acc else
  let row := 16 * c.toNat
  pointwise acc accOff len fun k e => e ^^^ mulTable[row + (x[xOff + k]! &&& 15).toNat]!

/-- Add `x[xOff, xOff + len)` into `acc[accOff, accOff + len)`. -/
@[inline] def addInto (acc : ByteArray) (accOff : Nat) (x : ByteArray) (xOff len : Nat) :
    ByteArray :=
  pointwise acc accOff len fun k e => e ^^^ x[xOff + k]!

end MAYO
