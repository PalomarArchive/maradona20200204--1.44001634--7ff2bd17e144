/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf007_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf007

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, -10000, 0, -10000, 0, -500, 10000, 0, 10000, 1750, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 288565937149850816), (1, 5505751730), (2, 2580333781), (3, 1946452183), (9, 11185269000), (10, 3436365407), (4, 305677075002426240), (5, 5458064797), (6, 2347891349), (7, 1748560026)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf007_P2B.neg)) [unpackBuckets160 Leaf007_P0.neg, unpackBuckets160 Leaf007_P1.neg, unpackBuckets160 Leaf007_P2.neg, unpackBuckets160 Leaf007_P3.neg, unpackBuckets160 Leaf007_P4.neg, unpackBuckets160 Leaf007_P5.neg, unpackBuckets160 Leaf007_P6.neg, unpackBuckets160 Leaf007_P7.neg, unpackBuckets160 Leaf007_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf007
