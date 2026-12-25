/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.M345Core

/-!
# Pure-`Int` Endpoint Minorant Checker via Exact Fejér–Riesz (`M345EndpointCore`)

Zero Mathlib, zero `Array`, zero `Rat`, zero Bernstein subdivision!
For `x ∈ [-1/4, 1/4]`, `X = cos(2πx) ∈ [0, 1]`, write `X = (1 + cos φ)/2`.
Certifies `D * (1 - X)^m - ∑ c_j cos(2π j x) ≥ 0` via ONE integer Fejér–Riesz
square `|∑ p_k e^{ikφ}|^2` and an exact `L1` residual check.
-/

@[expose] public section

namespace C1aLower.A1.M345

def polyAdd : List Int → List Int → List Int
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys
  | xs, [] => xs
  | [], ys => ys

def polySub : List Int → List Int → List Int
  | x :: xs, y :: ys => (x - y) :: polySub xs ys
  | xs, [] => xs
  | [], y :: ys => (-y) :: polySub [] ys

def polyScale (s : Int) : List Int → List Int
  | [] => []
  | x :: xs => (s * x) :: polyScale s xs

/-- Multiply cosine series `∑ a_k cos(kφ)` by `2 * (1 + sgn * cos φ)` (`sgn ∈ {1, -1}`). -/
def cosMulLinear (sgn : Int) : List Int → List Int
  | [] => []
  | a0 :: rest =>
      let rec go (prev : Int) : List Int → List Int
        | [] => [sgn * prev]
        | [x] => [2 * x + sgn * prev, sgn * x]
        | x :: y :: zs => (2 * x + sgn * prev + sgn * y) :: go x (y :: zs)
      match rest with
      | [] => [2 * a0, 2 * sgn * a0]
      | a1 :: rs => (2 * a0 + sgn * a1) :: go (2 * a0) (a1 :: rs)

def cosPowOneSub (m : Nat) (scale : Int) : List Int :=
  let rec go : Nat → List Int → List Int
    | 0, acc => acc
    | k + 1, acc => go k (cosMulLinear (-1) acc)
  go m [scale]

/-- Subtract `4^m * ∑ c_j cos(2π j x) = ∑ c_j * 2^{2m-j} * V_j(φ)` from `acc`. -/
def subChebPhiLoop (sh : Int) : List Int → List Int → List Int → List Int → List Int
  | [], _, _, acc => acc
  | cj :: cs, v0, v1, acc =>
      let acc' := if cj == 0 then acc else polySub acc (polyScale (cj * sh) v0)
      let v2 := polySub (cosMulLinear 1 v1) (polyScale 4 v0)
      subChebPhiLoop (sh / 2) cs v1 v2 acc'

def exactPhiCosCoeffs (m : Nat) (scale : Int) (coeffs : List Int) : List Int :=
  let sh4 : Int := ((1 : Nat) <<< (2 * m) : Nat)
  subChebPhiLoop sh4 coeffs [1] [1, 1] (cosPowOneSub m scale)

def realAutocorrLoop (p0 : List Int) : List Int → List Int
  | [] => []
  | x :: xs => dotList p0 (x :: xs) :: realAutocorrLoop p0 xs

def realAutocorrCos (p : List Int) : List Int :=
  match realAutocorrLoop p p with
  | [] => []
  | a0 :: rest => a0 :: polyScale 2 rest

def listAbsSum : List Int → Int
  | [] => 0
  | x :: xs => (x.natAbs : Int) + listAbsSum xs

def cosL1Nonneg : List Int → Bool
  | [] => true
  | d0 :: rest => decide (listAbsSum rest ≤ d0)

structure EndpointSpec where
  m : Nat
  R : Int
  coeffs : List Int
  pFR : List Int
  deriving Repr

/-- Complete pure-`Int` validity check of an endpoint minorant for `M = 144/100`
using the `sech`–AM-GM–Hölder bound `E(1/2) < 158558/100000`. -/
def checkEndpointSpec (ep : EndpointSpec) : Bool :=
  decide (1 ≤ ep.m) &&
  decide (ep.coeffs.length ≤ ep.m + 1) &&
  decide (ep.coeffs.length ≤ 209) &&
  decide (0 < ep.R) &&
  decide (100000 * 100000 * 2 * 314 * (ep.m : Int) * ep.R * ep.R ≥
    158558 * 158558 * 144 * BSCALE2 * BSCALE2 * BSCALE2 * BSCALE2) &&
  let ex := exactPhiCosCoeffs ep.m BSCALE2 ep.coeffs
  let ac := realAutocorrCos ep.pFR
  let sh4 : Int := ((1 : Nat) <<< (2 * ep.m) : Nat)
  let diff := polySub (polyScale BSCALE2 ex) (polyScale sh4 ac)
  cosL1Nonneg diff

/-- Emit `200 * w * (R - 10^8 * ∑ c_j * a_j)` into `Acc` (scale `200 * 10^{16}`). -/
def emitEndpointLoop (mult : Int) : Nat → List Int → Acc → Acc
  | _, [], st => st
  | 0, c0 :: cs, st => emitEndpointLoop mult 1 cs (addConst st (-(mult * BSCALE2 * c0)))
  | j + 1, cj :: cs, st =>
      let st' := if cj == 0 then st else addMono st 0 0 0 (fc false (j + 1)) (-(mult * BSCALE2 * cj))
      emitEndpointLoop mult (j + 2) cs st'

def emitEndpoint (ep : EndpointSpec) (w : Nat) (st : Acc) : Acc :=
  if w == 0 then st
  else
    let mult : Int := 200 * (w : Int)
    emitEndpointLoop mult 0 ep.coeffs (addConst st (mult * ep.R))

end C1aLower.A1.M345
