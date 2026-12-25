/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf048_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf048

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 650, 10000, 250, 10000, -10000, 600, -10000, 10000, -1300, 10000, -150, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 489575176443380864), (1, 12727602744), (2, 5883411585), (3, 4391952933), (9, 18047731247), (10, 6352297675), (4, 332672959493), (5, 14497647949), (6, 5944120983), (7, 4309382181)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf048_P2B.neg)) [unpackBuckets160 Leaf048_P0.neg, unpackBuckets160 Leaf048_P1.neg, unpackBuckets160 Leaf048_P2.neg, unpackBuckets160 Leaf048_P3.neg, unpackBuckets160 Leaf048_P4.neg, unpackBuckets160 Leaf048_P5.neg, unpackBuckets160 Leaf048_P6.neg, unpackBuckets160 Leaf048_P7.neg, unpackBuckets160 Leaf048_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf048
