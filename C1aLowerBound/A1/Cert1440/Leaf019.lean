/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf019_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf019

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 0, 2200, 0, 10000, -10000, 10000, -10000, 10000, -10000, -1050, -10000, 10000, -450, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -50, 10000, -10000, 10000, -10000, 100⟩
def eps : List (Nat × Nat) := [(0, 30791540575684460), (1, 1077401734), (2, 504692185), (3, 380307388), (9, 753828503458), (10, 1297601088), (4, 35123303090), (5, 1171758425), (6, 494763852), (7, 363697460)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf019_P2B.neg)) [unpackBuckets160 Leaf019_P0.neg, unpackBuckets160 Leaf019_P1.neg, unpackBuckets160 Leaf019_P2.neg, unpackBuckets160 Leaf019_P3.neg, unpackBuckets160 Leaf019_P4.neg, unpackBuckets160 Leaf019_P5.neg, unpackBuckets160 Leaf019_P6.neg, unpackBuckets160 Leaf019_P7.neg, unpackBuckets160 Leaf019_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf019
