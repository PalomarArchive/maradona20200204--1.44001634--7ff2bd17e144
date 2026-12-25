/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf031_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf031

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 400, -10000, 250, 1000, 10000, -10000, 10000, 350, 10000, -10000, 10000, -10000, -350, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 514533142436854528), (1, 32382270637), (2, 15380898116), (3, 11667668925), (9, 243547225215), (10, 32009838863), (4, 10616077833931198), (5, 39866593786), (6, 16041580459), (7, 11652189194)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf031_P2B.neg)) [unpackBuckets160 Leaf031_P0.neg, unpackBuckets160 Leaf031_P1.neg, unpackBuckets160 Leaf031_P2.neg, unpackBuckets160 Leaf031_P3.neg, unpackBuckets160 Leaf031_P4.neg, unpackBuckets160 Leaf031_P5.neg, unpackBuckets160 Leaf031_P6.neg, unpackBuckets160 Leaf031_P7.neg, unpackBuckets160 Leaf031_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf031
