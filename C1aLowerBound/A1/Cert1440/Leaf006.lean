/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf006_P8

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf006

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, -10000, 0, -10000, 0, -500, 10000, 0, 10000, -10000, 1750, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 3770653649315847), (1, 4889271122), (2, 2310580009), (3, 1752633015), (4, 234617164334027328), (5, 4498112802), (6, 1994499359), (7, 1505325009)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps none [unpackBuckets160 Leaf006_P0.neg, unpackBuckets160 Leaf006_P1.neg, unpackBuckets160 Leaf006_P2.neg, unpackBuckets160 Leaf006_P3.neg, unpackBuckets160 Leaf006_P4.neg, unpackBuckets160 Leaf006_P5.neg, unpackBuckets160 Leaf006_P6.neg, unpackBuckets160 Leaf006_P7.neg, unpackBuckets160 Leaf006_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf006
