/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf026_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf026

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 400, -10000, 250, -10000, 1000, -10000, 950, -10000, 800, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 78215389808782736), (1, 10610218806), (2, 5177939540), (3, 3972844656), (8, 25201239158), (9, 15008989952580546), (10, 12311689676), (4, 2456617522042), (5, 11832045180), (6, 5168370573), (7, 3851296676)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf026_P2B.neg)) [unpackBuckets160 Leaf026_P0.neg, unpackBuckets160 Leaf026_P1.neg, unpackBuckets160 Leaf026_P2.neg, unpackBuckets160 Leaf026_P3.neg, unpackBuckets160 Leaf026_P4.neg, unpackBuckets160 Leaf026_P5.neg, unpackBuckets160 Leaf026_P6.neg, unpackBuckets160 Leaf026_P7.neg, unpackBuckets160 Leaf026_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf026
