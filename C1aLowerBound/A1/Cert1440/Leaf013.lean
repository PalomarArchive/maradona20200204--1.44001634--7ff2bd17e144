/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf013_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf013

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 0, 1050, -10000, 0, -10000, 10000, -1050, 10000, -10000, 10000, -10000, 10000, -10000, -600, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, 750, 10000⟩
def eps : List (Nat × Nat) := [(0, 14727589022238738), (1, 1284575738), (2, 591432629), (3, 441512900), (8, 2425404706), (9, 5571006544563400), (10, 1315290179), (4, 25883445611), (5, 1262684097), (6, 547916414), (7, 405060023)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf013_P2B.neg)) [unpackBuckets160 Leaf013_P0.neg, unpackBuckets160 Leaf013_P1.neg, unpackBuckets160 Leaf013_P2.neg, unpackBuckets160 Leaf013_P3.neg, unpackBuckets160 Leaf013_P4.neg, unpackBuckets160 Leaf013_P5.neg, unpackBuckets160 Leaf013_P6.neg, unpackBuckets160 Leaf013_P7.neg, unpackBuckets160 Leaf013_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf013
