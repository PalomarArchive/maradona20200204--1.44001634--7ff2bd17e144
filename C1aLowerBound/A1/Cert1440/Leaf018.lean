/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf018_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf018

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 0, 2200, 0, 10000, -10000, 10000, -10000, 10000, -10000, -1050, -10000, 10000, -450, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, -50, -10000, 10000, -10000, 100⟩
def eps : List (Nat × Nat) := [(0, 30053060573946292), (1, 1385214893), (2, 649201905), (3, 489296118), (9, 18230635301878), (10, 1625356067), (4, 22442871393), (5, 1489212155), (6, 639930861), (7, 471287465)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf018_P2B.neg)) [unpackBuckets160 Leaf018_P0.neg, unpackBuckets160 Leaf018_P1.neg, unpackBuckets160 Leaf018_P2.neg, unpackBuckets160 Leaf018_P3.neg, unpackBuckets160 Leaf018_P4.neg, unpackBuckets160 Leaf018_P5.neg, unpackBuckets160 Leaf018_P6.neg, unpackBuckets160 Leaf018_P7.neg, unpackBuckets160 Leaf018_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf018
