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

/-- The product of two elements, by the table. -/
@[inline] def gmul (a b : UInt8) : UInt8 := mulTable[16 * a.toNat + b.toNat]!

/-- The first `n` elements of a byte string, low nibble first (the reference's `decode`). -/
def decode (b : ByteArray) (n : Nat) : ByteArray :=
  ⟨Array.ofFn (n := n) fun j =>
    if j.val % 2 = 0 then b[j.val / 2]! &&& 0xf else b[j.val / 2]! >>> 4⟩

/-- Elements, one per byte, as a byte string, two per byte low nibble first, the last byte's
high nibble zero when the count is odd (the reference's `encode`). -/
def encode (e : ByteArray) : ByteArray :=
  ⟨Array.ofFn (n := (e.size + 1) / 2) fun i =>
    e[2 * i.val]! ||| ((e[2 * i.val + 1]?).getD 0 <<< 4)⟩

/-- Add `c · x[xOff, xOff + len)` into `acc[accOff, accOff + len)`. -/
@[inline] def axpy (acc : ByteArray) (accOff : Nat) (c : UInt8) (x : ByteArray)
    (xOff len : Nat) : ByteArray :=
  if c == 0 then acc else
  let row := 16 * c.toNat
  pointwise acc accOff len fun k e => e ^^^ mulTable[row + x[xOff + k]!.toNat]!

/-- Add `x[xOff, xOff + len)` into `acc[accOff, accOff + len)`. -/
@[inline] def addInto (acc : ByteArray) (accOff : Nat) (x : ByteArray) (xOff len : Nat) :
    ByteArray :=
  pointwise acc accOff len fun k e => e ^^^ x[xOff + k]!

end MAYO
