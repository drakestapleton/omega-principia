/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
Same definitions and check value as Om4d01Mind4dLaw.lean.
Break reduction at byte boundaries. The Omega reader supplies the
intermediate values. Lean and the replay kernel check the transitions.
-/
namespace PrefixCRC

def crc32cPoly : BitVec 32 := 0x82F63B78#32

def crcBitStep (c : BitVec 32) : BitVec 32 :=
  if c.getLsbD 0 then (c >>> 1) ^^^ crc32cPoly else c >>> 1

def crcByteStep (c : BitVec 32) (b : BitVec 8) : BitVec 32 :=
  let c0 := c ^^^ (BitVec.zeroExtend 32 b)
  let c1 := crcBitStep c0
  let c2 := crcBitStep c1
  let c3 := crcBitStep c2
  let c4 := crcBitStep c3
  let c5 := crcBitStep c4
  let c6 := crcBitStep c5
  let c7 := crcBitStep c6
  crcBitStep c7

def crcFeed (c : BitVec 32) : List (BitVec 8) → BitVec 32
  | [] => c
  | b :: bs => crcFeed (crcByteStep c b) bs

def crc32c (bs : List (BitVec 8)) : BitVec 32 :=
  (crcFeed 0xFFFFFFFF#32 bs) ^^^ 0xFFFFFFFF#32

theorem byte1 : crcByteStep 0xffffffff#32 49#8 = 0x6f0a661c#32 := by
  decide +kernel

theorem byte2 : crcByteStep 0x6f0a661c#32 50#8 = 0x8caa3b9f#32 := by
  decide +kernel

theorem byte3 : crcByteStep 0x8caa3b9f#32 51#8 = 0xef84d04d#32 := by
  decide +kernel

theorem byte4 : crcByteStep 0xef84d04d#32 52#8 = 0x09c50b11#32 := by
  decide +kernel

theorem byte5 : crcByteStep 0x09c50b11#32 53#8 = 0xe72edcca#32 := by
  decide +kernel

theorem byte6 : crcByteStep 0xe72edcca#32 54#8 = 0xbeca8e79#32 := by
  decide +kernel

theorem byte7 : crcByteStep 0xbeca8e79#32 55#8 = 0xedbd6815#32 := by
  decide +kernel

theorem byte8 : crcByteStep 0xedbd6815#32 56#8 = 0x9f787f65#32 := by
  decide +kernel

theorem byte9 : crcByteStep 0x9f787f65#32 57#8 = 0x1cf96d7c#32 := by
  decide +kernel

theorem crc32c_check_123456789 :
    crc32c [49#8, 50#8, 51#8, 52#8, 53#8, 54#8, 55#8, 56#8, 57#8] = 0xE3069283#32 := by
  unfold crc32c
  rw [crcFeed, byte1, crcFeed, byte2, crcFeed, byte3, crcFeed, byte4, crcFeed, byte5,
      crcFeed, byte6, crcFeed, byte7, crcFeed, byte8, crcFeed, byte9, crcFeed]
  decide +kernel

#print axioms byte1
#print axioms byte2
#print axioms byte3
#print axioms byte4
#print axioms byte5
#print axioms byte6
#print axioms byte7
#print axioms byte8
#print axioms byte9
#print axioms crc32c_check_123456789

end PrefixCRC
