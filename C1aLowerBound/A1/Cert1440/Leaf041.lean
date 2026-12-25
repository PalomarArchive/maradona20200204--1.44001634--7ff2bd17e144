/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf041_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf041

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 650, 250, 10000, -10000, 10000, 700, 10000, -10000, 0, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -50, 10000⟩
def eps : List (Nat × Nat) := [(0, 336981042467781696), (1, 30950046545), (2, 14295868426), (3, 10683547416), (8, 62293496975), (9, 70864820867199200), (10, 32959772463), (4, 520865273512), (5, 30987674869), (6, 13417758804), (7, 9900567030)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf041_P2B.neg)) [unpackBuckets160 Leaf041_P0.neg, unpackBuckets160 Leaf041_P1.neg, unpackBuckets160 Leaf041_P2.neg, unpackBuckets160 Leaf041_P3.neg, unpackBuckets160 Leaf041_P4.neg, unpackBuckets160 Leaf041_P5.neg, unpackBuckets160 Leaf041_P6.neg, unpackBuckets160 Leaf041_P7.neg, unpackBuckets160 Leaf041_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf041
