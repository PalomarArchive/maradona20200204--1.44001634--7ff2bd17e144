/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf045_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf045

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 650, 10000, 250, 10000, -10000, 600, -10000, 10000, -10000, -1300, -10000, 10000, -10000, -150, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 527149670279155584), (1, 39184652840), (2, 18310178709), (3, 13744596132), (9, 54748819558), (10, 19925539272), (4, 39079409100074), (5, 47979274657), (6, 19045674516), (7, 13740441915)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf045_P2B.neg)) [unpackBuckets160 Leaf045_P0.neg, unpackBuckets160 Leaf045_P1.neg, unpackBuckets160 Leaf045_P2.neg, unpackBuckets160 Leaf045_P3.neg, unpackBuckets160 Leaf045_P4.neg, unpackBuckets160 Leaf045_P5.neg, unpackBuckets160 Leaf045_P6.neg, unpackBuckets160 Leaf045_P7.neg, unpackBuckets160 Leaf045_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf045
