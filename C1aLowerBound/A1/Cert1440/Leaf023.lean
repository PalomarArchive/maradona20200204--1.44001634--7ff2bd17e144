/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf023_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf023

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 0, 2200, 0, 10000, -10000, 10000, -10000, 10000, -1050, 10000, -10000, 10000, -10000, -1050, -10000, 10000, -550, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 88654956976025456), (1, 11063474860), (2, 5197473490), (3, 3919889304), (9, 20247562318), (10, 6468344932), (4, 75450164444259120), (5, 12131648221), (6, 5049446347), (7, 3710188434)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf023_P2B.neg)) [unpackBuckets160 Leaf023_P0.neg, unpackBuckets160 Leaf023_P1.neg, unpackBuckets160 Leaf023_P2.neg, unpackBuckets160 Leaf023_P3.neg, unpackBuckets160 Leaf023_P4.neg, unpackBuckets160 Leaf023_P5.neg, unpackBuckets160 Leaf023_P6.neg, unpackBuckets160 Leaf023_P7.neg, unpackBuckets160 Leaf023_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf023
