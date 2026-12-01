import QECSoundness
open QECSoundness
namespace QEC101_68_7

def codeN : Nat := 101
def codeK : Nat := 68
def codeR : Nat := 33
def synMask : Nat := 0x1ffffffff

def xRow : Nat → Nat
  | 0 => 0x105e66404803042b2900afcb29
  | 1 => 0x17bd776f9c35ad2c8610744a45
  | 2 => 0x14a1d92b893e377b9030ff1341
  | 3 => 0x9b9164413f6061b477fa3b148
  | 4 => 0x46ab44cc874d5626868de67b1
  | 5 => 0x7a7247a5253ea01dda07125f8
  | 6 => 0xa78705efd3ba5eca88cc234b4
  | 7 => 0x224f5428771d6cae7fefe16b
  | 8 => 0x123f259f5a3170d14a1df44380
  | 9 => 0xe49bfddc673d8692d583b9b6a
  | 10 => 0x19a8462c6e45b4ef1135ccec8f
  | 11 => 0x1558f2097f9274e37ec8ef8c20
  | 12 => 0x160d227a4b71010ef03f3dcf92
  | 13 => 0x72d7b1584989325bfb06c222
  | 14 => 0xfe01e3d378afcf71a9da31b0a
  | 15 => 0x104b33d556ac9647e5430a1843
  | 16 => 0x9e1878befde0994ae37ac1b75
  | 17 => 0xd72ff3324f53cb4df161b49d0
  | 18 => 0x189287416bc6173ccb97b135de
  | 19 => 0x159e871ea2926197c5e49caf99
  | 20 => 0x292483f9ffba01ff19472274c
  | 21 => 0x1ebd4d789a273096e6c1d84383
  | 22 => 0x2add8797b63af7e729441753f
  | 23 => 0x10d7816c530921d25ab7a295db
  | 24 => 0x9abaf84224e50193954464585
  | 25 => 0x2953ebcd0e0be714909090e56
  | 26 => 0x78a9ba6d025c6c4cdf6cdede4
  | 27 => 0x187df5ad28f73bd5a33bce75a3
  | 28 => 0x9da82c8b4e988be760914b74f
  | 29 => 0x9e98b9b4547f3990c7ea0d76c
  | 30 => 0x1d8c654561c78d0c2649ae5375
  | 31 => 0x1cf3f230390fff3e4a33654f0f
  | 32 => 0xe907ba1b096582e0c3691cff
  | _ => 0

def zRow : Nat → Nat
  | 0 => 0x14c7958ff99d525727b6bc270a
  | 1 => 0xe6520a649f12414fbf8ab7cd3
  | 2 => 0x1097f0c01ec3873374a07fff06
  | 3 => 0x1e1de6fd9dfa53516b1b1df25e
  | 4 => 0x16a67e98d6de2e37983197d504
  | 5 => 0xda51c4ccefc50cf15025bbd28
  | 6 => 0xc001c236b2df11d64edcab659
  | 7 => 0x14fc39c2f056dc6be6920a8f9f
  | 8 => 0x197955cfc67952e3ea24a6c847
  | 9 => 0x1284cdb29f8f66b09109059b1b
  | 10 => 0x1dd3299a868df01e04a8f3afe3
  | 11 => 0x10e58acea48ddbe473eeb2bf31
  | 12 => 0xcabf0f258d87f2b3bd431fa66
  | 13 => 0x1a0aa65e343b5858e70912948b
  | 14 => 0x5edb8a7f667864ece2f710e13
  | 15 => 0x1fdf3a76b849bcb1a2abea3116
  | 16 => 0x1d78720f54fdfa11fdcf673fb8
  | 17 => 0x13e83d7219597b063b58662ce3
  | 18 => 0x19edc95b1d8564700bdf5cef09
  | 19 => 0x1a9a9e0473f9455e11d1a95800
  | 20 => 0x122181ae623ea471bbf35fd15f
  | 21 => 0xf592f645d57a362398a73e7e8
  | 22 => 0xcd899e65d93d431477bf8fb4b
  | 23 => 0xca95d6eeac3bf662ca389e36c
  | 24 => 0x18a1969b427f80a0eb864023c0
  | 25 => 0x44b788aaf9b913a453a926088
  | 26 => 0x1f9f9ede769ba7dcc2ce9cff94
  | 27 => 0x195a4ca9785a43e51e1a012a83
  | 28 => 0x14df16eefb45a4b2fe3665edfa
  | 29 => 0x15398b3a85a79ce40acdf873cf
  | 30 => 0x1c48fb2b5f7af5efce83f7f042
  | 31 => 0x5b20061ec07590b8c56b905c2
  | 32 => 0x1112d1586124ca17bb96f1e429
  | _ => 0

def G_code : Fin 33 → Pauli 101 := fun i =>
  (fun q => Nat.testBit (xRow i.val) q.val, fun q => Nat.testBit (zRow i.val) q.val)

def synTbl_code : Nat := 0xdad9994d322b2741efa3f5f3ab4caf3227c93a324137b6d5a865971d9ac42a5a367b70ea7d8092bc5e00ce0a6c4043aa21aec9644851d42d30ab584f8a4162339a9bfbfea2172573b7ad7c5c84fa5b883ea512d33e6c1c23d0f13352c6cbfca19759b2936bd663a6af8a52f78d30b1903876ed3beb44fad9fbbfc620bdd9b7384ae811230a02655fc2e5856912b3d43639e08b415ce2aa700eaf864cb86f69ba5fd89350195ee7950a59571e83705ee7fb6c8722cc7a542898e22485bfb5960536e64223f49eecc49dd5a390ba97aaf97a3ea499c8c7413b921421bbbb3bc2ad0a89854b2f67bb0ed511bcf08995a4f6e1ffd167529a81806acd203db6be8e1ac1ec0f032051fc9f9f80d18007d417e7f880456ae50e492fbca735cd65d80299b31de4e84cf8f2d24a43be22fc689ebcf824a0d6c30456c724f9d7cafbb5fe54b4e4b6c25de24f98c7da0a7cf495d4f33ba96483622cc77d7ffc350a955279a15fac19920a8292a4b9cdef0b1c812b2ca033ee77679dd0466c5bf71eefca8f9d1f5e9005b29e99819e98e8c1e54f8dfbe5bc3a5a8b8dfe53b5293afb8c43a9eebb6b9a49bdaced42fc3013ce427332b79e55996617203fbbe5057984774495dad03f83556132e4dc04967cd2d6372d0fe40409b3478fc45f9ce0c7b5736b82cd5e8df5fdafcad03ce527bd6119616a23b015228206c6ff89ef66377de8a5f3dc8c8f02213c6efde6b82594deed27849ed89aa77881a34a1c5d2fa95daeff0629ca58eec527f3c8df8d6fdfde8f81a12ab67b2873395dfc73310da8ee9b3a5084b30e4279ff4ff9376cd355f49acc54b7965224f2b93eaac9b3e51c5877bd37ac0da326d21b1516820ee24365343c93c646ccdf3a6e694b68b9f6cc55c8900590ca35b1d9333944d7a334c3599d54309941abc6609e55a6a01f4022c80c4f94cfa0ec0cfd4365e34d4ba6cbd50d248cddae7bf49b94d6d163a9aeffd84322cbb4cbe375c622f78aa0b67b1821d38361eb3162dc7fd4c2b64526399094aa6a321f1f83bd2aa55b5f1a4af680ac633cb790a323fad92e7374861fc873754478e4b837fa1ed96feb9382ba0b4e7123088c7ab2e335a311b3b9cf84f4b30904749f0923076346d5e303aeb53c3b5f8fe6dd44695dd5dc9e742b8aaa6d60b272e96c64005b1ced3157d56f98b8630ce0103c7a98a606fe74566141f4a7827e3430596f6731f82ef65b56528aa98522f8c212f967e7ad5912697812d0cd579bc4b38aab75dde3b34bc2136546795923d003dec0b99fb92b21b4191225df55c8da82aca09cdc9e087590f6111dff5c8a9dd3c0be876a97d620c1bbc4b18a65c08e3656a6eef9b22354df80f93258d700df6b8bbe232043fa1aa3c12ab75ff06bdd07fb253785840f84cdbcce8f87beaf71e7aa715cf4aa937203bd123c7d14dd093d972a0b818e82e851cac9325d5ba4233adf62f7f8649e19196ab7b172ac7d607c01751a441f44d53d0fff3373c491aed623593bb7e088f58eee625c38b809f17fe79c6f8e4e3c195e3170930c8b374fd9a4481a5c305ef018713d7e9857f6e10fbfdc1c70ca13b67bb7f70b769e472e62e2de55ecd24056e843f7fd4ef56beb1d6bb28d31f286d70ab82fc8c920b0ecb2fc9769782ae78f90aa51f388db46d88255e310a31c20ab6f6d5d50b3c41c02823959482296440d86e2354ccbd48ba7a78b2bbdf7550442124848ce58ad8043f35c9ed00f852f78f78dff5aaf67a6125e50acdf8400000000

def pivCols : Fin 33 → Fin 101 × Bool := fun j => match j.val with
  | 0 => (⟨0, by omega⟩, false)
  | 1 => (⟨1, by omega⟩, false)
  | 2 => (⟨2, by omega⟩, false)
  | 3 => (⟨3, by omega⟩, false)
  | 4 => (⟨4, by omega⟩, false)
  | 5 => (⟨5, by omega⟩, false)
  | 6 => (⟨6, by omega⟩, false)
  | 7 => (⟨7, by omega⟩, false)
  | 8 => (⟨8, by omega⟩, false)
  | 9 => (⟨9, by omega⟩, false)
  | 10 => (⟨10, by omega⟩, false)
  | 11 => (⟨11, by omega⟩, false)
  | 12 => (⟨12, by omega⟩, false)
  | 13 => (⟨13, by omega⟩, false)
  | 14 => (⟨14, by omega⟩, false)
  | 15 => (⟨15, by omega⟩, false)
  | 16 => (⟨16, by omega⟩, false)
  | 17 => (⟨17, by omega⟩, false)
  | 18 => (⟨18, by omega⟩, false)
  | 19 => (⟨19, by omega⟩, false)
  | 20 => (⟨20, by omega⟩, false)
  | 21 => (⟨21, by omega⟩, false)
  | 22 => (⟨22, by omega⟩, false)
  | 23 => (⟨23, by omega⟩, false)
  | 24 => (⟨24, by omega⟩, false)
  | 25 => (⟨25, by omega⟩, false)
  | 26 => (⟨26, by omega⟩, false)
  | 27 => (⟨27, by omega⟩, false)
  | 28 => (⟨28, by omega⟩, false)
  | 29 => (⟨29, by omega⟩, false)
  | 30 => (⟨30, by omega⟩, false)
  | 31 => (⟨31, by omega⟩, false)
  | 32 => (⟨32, by omega⟩, false)
  | _ => (⟨0, by omega⟩, false)

def invRow : Nat → Nat
  | 0 => 0x1deb66664
  | 1 => 0xb2e2a1ec
  | 2 => 0xd4890455
  | 3 => 0x18b930d75
  | 4 => 0x1ad563185
  | 5 => 0xe864e2af
  | 6 => 0x8d6d08e6
  | 7 => 0xbf9f582a
  | 8 => 0x1f1689795
  | 9 => 0xadfc11c0
  | 10 => 0x1b030091a
  | 11 => 0x3fa81480
  | 12 => 0x1a4d9887
  | 13 => 0x1c7d3b76f
  | 14 => 0x1632cba66
  | 15 => 0x59234390
  | 16 => 0x11168d35b
  | 17 => 0x13da563ba
  | 18 => 0x189ab176c
  | 19 => 0x15cbd6ce6
  | 20 => 0x8e0cf4d4
  | 21 => 0x1387b82ac
  | 22 => 0xc23b9538
  | 23 => 0x1cfae42a7
  | 24 => 0x1636faa3c
  | 25 => 0x155b98c46
  | 26 => 0x1f83e348c
  | 27 => 0x1a2f26cfd
  | 28 => 0x8bcd21df
  | 29 => 0xdcf63b07
  | 30 => 0x1796e03b3
  | 31 => 0x1297645b3
  | 32 => 0xea7ce9fc
  | _ => 0

def invB : Fin 33 → Fin 33 → Bool := fun j t => Nat.testBit (invRow j.val) t.val

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

theorem comm_ok : AllCommute G_code :=
  allCommute_of_check G_code rfl

theorem rank_ok : LinearIndependentZ2 G_code :=
  linearIndependentZ2_of_check G_code pivCols invB rfl

theorem synTbl_ok : checkSynTbl G_code synTbl_code = true :=
  checkSynTbl_of_fast G_code synTbl_code rfl

end QEC101_68_7
