module
public import C1aLowerBound.Extension.Amplitude

@[expose] public section

namespace C1aLower.A1.M345.Loss
open C1aLower.A1.SineSDPMath
def pairWeight (p : Nat × Nat) : Nat :=
  if p.1 == 0 then (if p.2 == 0 then 10000 else 6200)
  else if p.2 == 0 then 6200 else 3844
def quart (key : Nat) : Nat :=
  let a := pairWeight (unTri (key/946))
  let b := pairWeight (unTri (key%946))
  if a*b ≤ 24000000 then 2400 else 10000
def factor (k : Nat) : Nat :=
  if k < 88000 then pairWeight (unTri k)
  else if k < 89000 then if k == 88000 then 10000 else 1500
  else if k < 90000 then 10000
  else if k < 140000 then if k < 91849 then 10000 else 1500
  else quart (k-140000)
def weightedPair (k : Nat) (v : Int) : Int :=
  if k == 0 then 10000*v else (factor k : Int)*|v|
def weightRow : List (Nat × Nat × Int) → Int
  | [] => 0
  | (_,k,v)::xs => weightedPair k v + weightRow xs
def chargeB (p : BucketsAcc) := 10000*p.2 + (p.1.map weightRow).sum
def joined (bs : List BucketsAcc) (wide : BucketsAcc) (ep : Acc) : BucketsAcc :=
  let reg := mergeBucketsLoop 10 bs
  let lhsB := (reg.1.map (scalePairs (-BSCALE2)), (-BSCALE2) * reg.2)
  let f := mergeBucketsAcc lhsB (ep.1.toBuckets16,ep.2)
  mergeBucketsAcc f (wide.1.map negPairs,-wide.2)
def certifiedBudget (bs : List BucketsAcc) (wide : BucketsAcc) (eps : List (Nat × Nat))
    (gain : Int) : Option Int := do
  let ep ← runEndpoints eps
  pure (-((chargeB (joined bs wide ep)+9999)/10000)+200*gain)
example : factor 145012 ≤ 10000 := by decide +kernel
example : factor 74201 ≤ 10000 := by decide +kernel
end C1aLower.A1.M345.Loss
