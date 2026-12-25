/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf014_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf014

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 0, 1050, -10000, 0, -10000, 10000, -1050, 10000, -10000, 10000, -10000, 10000, -600, 10000, -10000, 10000, -10000, 10000, -10000, 1050, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 92224748765517872), (1, 6663570157), (2, 3082090126), (3, 2306613703), (9, 19766245123), (10, 4613125798), (4, 95573819894), (5, 6350662313), (6, 2813018385), (7, 2091114768)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf014_P2B.neg)) [unpackBuckets160 Leaf014_P0.neg, unpackBuckets160 Leaf014_P1.neg, unpackBuckets160 Leaf014_P2.neg, unpackBuckets160 Leaf014_P3.neg, unpackBuckets160 Leaf014_P4.neg, unpackBuckets160 Leaf014_P5.neg, unpackBuckets160 Leaf014_P6.neg, unpackBuckets160 Leaf014_P7.neg, unpackBuckets160 Leaf014_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf014
