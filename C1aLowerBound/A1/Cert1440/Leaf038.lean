/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf038_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf038

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 400, 10000, -10000, 250, -10000, 10000, 200, 10000, -10000, 10000, -10000, 10000, -1150, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 138463061362373520), (1, 4327250351), (2, 2051226604), (3, 1551010958), (9, 22996050861), (10, 4020664609), (4, 933391549808), (5, 5531714235), (6, 2219577021), (7, 1605012832)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf038_P2B.neg)) [unpackBuckets160 Leaf038_P0.neg, unpackBuckets160 Leaf038_P1.neg, unpackBuckets160 Leaf038_P2.neg, unpackBuckets160 Leaf038_P3.neg, unpackBuckets160 Leaf038_P4.neg, unpackBuckets160 Leaf038_P5.neg, unpackBuckets160 Leaf038_P6.neg, unpackBuckets160 Leaf038_P7.neg, unpackBuckets160 Leaf038_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf038
