/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf015_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf015

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 0, 1050, -10000, 0, -10000, 10000, -1050, 10000, -10000, 10000, -10000, 10000, -600, 10000, -10000, 10000, -10000, 10000, 1050, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 95526693052308384), (1, 11232308459), (2, 5403042105), (3, 4120859347), (9, 5669615708757743), (10, 12326146200), (4, 2030136179814), (5, 12943164912), (6, 5534067891), (7, 4089843294)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf015_P2B.neg)) [unpackBuckets160 Leaf015_P0.neg, unpackBuckets160 Leaf015_P1.neg, unpackBuckets160 Leaf015_P2.neg, unpackBuckets160 Leaf015_P3.neg, unpackBuckets160 Leaf015_P4.neg, unpackBuckets160 Leaf015_P5.neg, unpackBuckets160 Leaf015_P6.neg, unpackBuckets160 Leaf015_P7.neg, unpackBuckets160 Leaf015_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf015
