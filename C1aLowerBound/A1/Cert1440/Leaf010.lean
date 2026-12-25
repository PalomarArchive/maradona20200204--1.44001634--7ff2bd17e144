/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf010_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf010

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 0, 1050, -10000, 0, -10000, 10000, -10000, -1050, -10000, 10000, -10000, 10000, -500, 10000, -10000, 10000, -10000, 850, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 452017083477449536), (1, 12692436829), (2, 5877935947), (3, 4396029785), (9, 19263159904), (10, 6579712431), (4, 220108912520), (5, 13369898074), (6, 5645794576), (7, 4142454322)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf010_P2B.neg)) [unpackBuckets160 Leaf010_P0.neg, unpackBuckets160 Leaf010_P1.neg, unpackBuckets160 Leaf010_P2.neg, unpackBuckets160 Leaf010_P3.neg, unpackBuckets160 Leaf010_P4.neg, unpackBuckets160 Leaf010_P5.neg, unpackBuckets160 Leaf010_P6.neg, unpackBuckets160 Leaf010_P7.neg, unpackBuckets160 Leaf010_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf010
