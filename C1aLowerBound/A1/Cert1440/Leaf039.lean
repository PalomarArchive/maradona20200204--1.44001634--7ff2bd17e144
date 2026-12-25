/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf039_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf039

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 650, 250, 10000, -10000, 10000, -10000, 700, -10000, 0, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 50220245378955576), (1, 6073610380), (2, 2813754221), (3, 2106400352), (8, 11275485768), (9, 25494202170369044), (10, 6325682236), (4, 86534286966), (5, 5860262782), (6, 2593006057), (7, 1927280530)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf039_P2B.neg)) [unpackBuckets160 Leaf039_P0.neg, unpackBuckets160 Leaf039_P1.neg, unpackBuckets160 Leaf039_P2.neg, unpackBuckets160 Leaf039_P3.neg, unpackBuckets160 Leaf039_P4.neg, unpackBuckets160 Leaf039_P5.neg, unpackBuckets160 Leaf039_P6.neg, unpackBuckets160 Leaf039_P7.neg, unpackBuckets160 Leaf039_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf039
