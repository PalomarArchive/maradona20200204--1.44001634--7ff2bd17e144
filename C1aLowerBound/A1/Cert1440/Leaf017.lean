/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf017_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf017

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 0, 2200, 0, 10000, -10000, 10000, -10000, 10000, -10000, -1050, -10000, 10000, -10000, -450, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 111186563917149312), (1, 10722490387), (2, 5076486130), (3, 3838989731), (9, 14795880298), (10, 5442906319), (4, 13590625255490472), (5, 12914354451), (6, 5277379368), (7, 3847409892)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf017_P2B.neg)) [unpackBuckets160 Leaf017_P0.neg, unpackBuckets160 Leaf017_P1.neg, unpackBuckets160 Leaf017_P2.neg, unpackBuckets160 Leaf017_P3.neg, unpackBuckets160 Leaf017_P4.neg, unpackBuckets160 Leaf017_P5.neg, unpackBuckets160 Leaf017_P6.neg, unpackBuckets160 Leaf017_P7.neg, unpackBuckets160 Leaf017_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf017
