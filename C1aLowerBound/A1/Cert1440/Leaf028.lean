/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf028_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf028

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 400, -10000, 250, -10000, 1000, -10000, 10000, 800, 10000, -10000, 10000, -10000, -1100, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 117733222983768496), (1, 7689257072), (2, 3612929736), (3, 2726006426), (8, 16731777123), (9, 3106671835792325), (10, 8882290397), (4, 827032238670), (5, 8795148375), (6, 3625097619), (7, 2648902971)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf028_P2B.neg)) [unpackBuckets160 Leaf028_P0.neg, unpackBuckets160 Leaf028_P1.neg, unpackBuckets160 Leaf028_P2.neg, unpackBuckets160 Leaf028_P3.neg, unpackBuckets160 Leaf028_P4.neg, unpackBuckets160 Leaf028_P5.neg, unpackBuckets160 Leaf028_P6.neg, unpackBuckets160 Leaf028_P7.neg, unpackBuckets160 Leaf028_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf028
