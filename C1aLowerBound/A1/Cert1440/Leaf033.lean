/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf033_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf033

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 400, -10000, 250, 1000, 10000, -10000, 10000, -10000, 10000, -600, 10000, -350, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 485517220762317504), (1, 48021841044), (2, 22711759670), (3, 17170046053), (9, 122866498466), (10, 29948718528), (4, 51661934001534528), (5, 53477015617), (6, 22377069557), (7, 16462757655)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf033_P2B.neg)) [unpackBuckets160 Leaf033_P0.neg, unpackBuckets160 Leaf033_P1.neg, unpackBuckets160 Leaf033_P2.neg, unpackBuckets160 Leaf033_P3.neg, unpackBuckets160 Leaf033_P4.neg, unpackBuckets160 Leaf033_P5.neg, unpackBuckets160 Leaf033_P6.neg, unpackBuckets160 Leaf033_P7.neg, unpackBuckets160 Leaf033_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf033
