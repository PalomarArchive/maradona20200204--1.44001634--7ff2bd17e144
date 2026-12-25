/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf004_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf004

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, -10000, 0, -10000, 0, -10000, 10000, -10000, 0, -200, 10000, -10000, 10000, -150, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 406004582925940672), (1, 19347983025), (2, 9125328282), (3, 6895935247), (9, 38476056591), (10, 11907855491), (4, 28532495484343360), (5, 19421501700), (6, 8383199860), (7, 6251869468)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf004_P2B.neg)) [unpackBuckets160 Leaf004_P0.neg, unpackBuckets160 Leaf004_P1.neg, unpackBuckets160 Leaf004_P2.neg, unpackBuckets160 Leaf004_P3.neg, unpackBuckets160 Leaf004_P4.neg, unpackBuckets160 Leaf004_P5.neg, unpackBuckets160 Leaf004_P6.neg, unpackBuckets160 Leaf004_P7.neg, unpackBuckets160 Leaf004_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf004
