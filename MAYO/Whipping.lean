/-
  assay-mayo - MAYO signatures on the Assay library
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import MAYO.Field
public import MAYO.Parameters

/-!
# The whipped map's constants

MAYO reads an `m`-vector as an element of `R = GF(16)[z]/(f(z))`, coefficient `i` the
coefficient of `zⁱ`. The matrix `E_{ij}` of the specification multiplies by `z^{Z[i, j]}`,
where `Z` is the parameter set's whipping schedule, a symmetric `k × k` matrix of distinct
exponents. Every `f` has the form `z^m + c₃ z³ + c₂ z² + c₁ z + c₀`, so multiplying by `z`
shifts the coefficients up and adds `c · (c₀, c₁, c₂, c₃)` for the coefficient `c` that leaves
the top. This file holds the tails `(c₀, c₁, c₂, c₃)` and the schedules as the reference's
`include/mayo_constants.h` lists them, and the multiplication by `z^e`.
-/

@[expose] public section

namespace MAYO

open Assay.Kat.Bytes

/-- The low coefficients `(c₀, c₁, c₂, c₃)` of `f(z) = z^m + c₃ z³ + c₂ z² + c₁ z + c₀`, per `m`
(`F_TAIL_64`, `F_TAIL_80`, `F_TAIL_108`, `F_TAIL_142`). -/
def fTail : Nat → List UInt8
  | 64 => [8, 0, 2, 8]
  | 80 => [2, 0, 4, 2]
  | 108 => [8, 0, 1, 7]
  | 142 => [4, 0, 8, 1]
  | _ => [0, 0, 0, 0]

/-- The whipping schedule per `k`, as the position `(row, column)`, `row ≥ column`, of each
label `l = 0, 1, …` (`WHIP_POS_5`, `WHIP_POS_10`, `WHIP_POS_11`, `WHIP_POS_12`). -/
def whipPositions : Nat → List (Nat × Nat)
  | 5 => [(1,1), (3,2), (4,1), (2,0), (3,0), (4,2), (4,0), (4,4), (2,2), (4,3), (3,1), (0,0),
      (3,3), (1,0), (2,1)]
  | 10 => [(5,1), (6,4), (8,5), (8,8), (9,2), (8,0), (1,1), (2,0), (7,2), (9,7), (0,0), (6,1),
      (6,0), (5,5), (7,1), (3,3), (3,2), (7,5), (9,4), (4,1), (7,6), (8,2), (4,4), (8,3),
      (5,0), (1,0), (5,3), (9,0), (9,9), (8,7), (5,2), (9,8), (7,0), (5,4), (9,3), (7,4),
      (6,6), (8,1), (7,7), (4,3), (4,0), (8,4), (4,2), (9,6), (3,0), (2,1), (6,5), (9,5),
      (6,3), (8,6), (3,1), (2,2), (9,1), (6,2), (7,3)]
  | 11 => [(5,4), (9,6), (10,8), (8,5), (4,0), (4,3), (2,2), (5,0), (10,5), (9,8), (7,3),
      (3,1), (9,1), (1,0), (7,0), (3,2), (6,2), (10,6), (3,3), (5,1), (10,1), (5,3), (5,5),
      (10,4), (9,3), (8,8), (7,7), (6,5), (6,3), (7,4), (8,6), (10,3), (3,0), (10,10), (7,2),
      (0,0), (8,1), (6,6), (4,4), (2,0), (6,0), (10,7), (2,1), (8,0), (8,2), (7,6), (9,2),
      (5,2), (9,5), (7,1), (10,2), (8,3), (8,7), (9,9), (8,4), (1,1), (6,4), (4,2), (6,1),
      (9,7), (9,4), (7,5), (9,0), (4,1), (10,0), (10,9)]
  | 12 => [(5,0), (9,5), (7,4), (11,9), (8,4), (6,3), (6,4), (1,1), (10,3), (9,1), (7,2),
      (10,2), (7,0), (11,10), (6,6), (11,1), (4,3), (9,3), (7,3), (11,2), (9,0), (10,5),
      (6,5), (8,5), (4,0), (6,0), (3,2), (5,4), (9,9), (7,6), (1,0), (6,1), (11,0), (8,8),
      (9,2), (8,1), (10,8), (2,1), (11,4), (10,7), (8,2), (4,4), (8,3), (4,1), (8,6), (5,2),
      (10,9), (7,1), (11,5), (7,5), (10,10), (9,4), (2,0), (3,0), (6,2), (3,1), (11,7),
      (10,0), (7,7), (9,7), (5,3), (3,3), (0,0), (5,5), (2,2), (9,6), (11,11), (8,7), (10,4),
      (10,1), (5,1), (8,0), (11,6), (9,8), (11,8), (11,3), (4,2), (10,6)]
  | _ => []

/-- The exponent `Z[i, j]` of the whipping schedule for `k`: the label at `(i, j)`, read
symmetrically. -/
def whipExponent (k i j : Nat) : Nat :=
  ((whipPositions k).findIdx? (· == (max i j, min i j))).getD 0

namespace ParamSet

variable (p : ParamSet)

/-- Multiply the `m`-vector `u` (an element of `R`) by `z`: shift the coefficients up and add
`c · (c₀, c₁, c₂, c₃)` for the coefficient `c` that leaves the top. -/
def mulZ (u : ByteArray) : ByteArray :=
  let m := p.m
  let tail := fTail m
  let top := u[m - 1]!
  ⟨Array.ofFn (n := m) fun c =>
    (if c.val = 0 then 0 else u[c.val - 1]!) ^^^ (if c.val < 4 then gmul top tail[c.val]! else 0)⟩

/-- Multiply the `m`-vector `u` (an element of `R`) by `z^e`. -/
def mulZPow (e : Nat) (u : ByteArray) : ByteArray := p.mulZ^[e] u

/-- `E_{ij} u`: multiply `u` by `z^{Z[i, j]}`. -/
def mulE (i j : Nat) (u : ByteArray) : ByteArray := p.mulZPow (whipExponent p.k i j) u

end ParamSet

end MAYO
