/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf021_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf021

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 0, 2200, 0, 10000, -10000, 10000, -10000, 10000, -10000, -1050, -10000, 10000, -450, 10000, -10000, 10000, 350, 10000, -10000, 10000, -10000, 10000, -10000, 10000, 100, 10000⟩
def eps : List (Nat × Nat) := [(0, 129104100554098832), (1, 4150918937), (2, 1928815576), (3, 1443865673), (9, 5673770208), (10, 2077375160), (4, 154889233447), (5, 4817084616), (6, 1960153671), (7, 1422095852)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf021_P2B.neg)) [unpackBuckets160 Leaf021_P0.neg, unpackBuckets160 Leaf021_P1.neg, unpackBuckets160 Leaf021_P2.neg, unpackBuckets160 Leaf021_P3.neg, unpackBuckets160 Leaf021_P4.neg, unpackBuckets160 Leaf021_P5.neg, unpackBuckets160 Leaf021_P6.neg, unpackBuckets160 Leaf021_P7.neg, unpackBuckets160 Leaf021_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf021
