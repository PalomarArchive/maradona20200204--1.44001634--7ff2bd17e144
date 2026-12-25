/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf052_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf052

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 650, 10000, 250, 10000, 600, 10000, -10000, 10000, 450, 10000, -10000, 10000, -400, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 550610260394723264), (1, 31455829533), (2, 14566728736), (3, 10877187189), (9, 43012190161), (10, 15315187810), (4, 1788478293309), (5, 38439148968), (6, 15324214533), (7, 11005730630)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf052_P2B.neg)) [unpackBuckets160 Leaf052_P0.neg, unpackBuckets160 Leaf052_P1.neg, unpackBuckets160 Leaf052_P2.neg, unpackBuckets160 Leaf052_P3.neg, unpackBuckets160 Leaf052_P4.neg, unpackBuckets160 Leaf052_P5.neg, unpackBuckets160 Leaf052_P6.neg, unpackBuckets160 Leaf052_P7.neg, unpackBuckets160 Leaf052_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf052
