/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf027_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf027

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 400, -10000, 250, -10000, 1000, 950, 10000, -10000, 800, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 90787681647791088), (1, 8513101907), (2, 3998811228), (3, 2997287492), (4, 93558852065383808), (5, 9752159426), (6, 4039017364), (7, 2953372837)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf027_P2B.neg)) [unpackBuckets160 Leaf027_P0.neg, unpackBuckets160 Leaf027_P1.neg, unpackBuckets160 Leaf027_P2.neg, unpackBuckets160 Leaf027_P3.neg, unpackBuckets160 Leaf027_P4.neg, unpackBuckets160 Leaf027_P5.neg, unpackBuckets160 Leaf027_P6.neg, unpackBuckets160 Leaf027_P7.neg, unpackBuckets160 Leaf027_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf027
