/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf043_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf043

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 650, 250, 10000, -10000, 10000, -10000, 1500, 0, 10000, -10000, 10000, 150, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 509999429927060992), (1, 24639462315), (2, 11431707341), (3, 8552164604), (9, 38537484994), (10, 12863625353), (4, 1401499771264), (5, 28087029179), (6, 11506462119), (7, 8352825161)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf043_P2B.neg)) [unpackBuckets160 Leaf043_P0.neg, unpackBuckets160 Leaf043_P1.neg, unpackBuckets160 Leaf043_P2.neg, unpackBuckets160 Leaf043_P3.neg, unpackBuckets160 Leaf043_P4.neg, unpackBuckets160 Leaf043_P5.neg, unpackBuckets160 Leaf043_P6.neg, unpackBuckets160 Leaf043_P7.neg, unpackBuckets160 Leaf043_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf043
