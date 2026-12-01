import QECSoundness
open QECSoundness
namespace QEC104_71_7

def codeN : Nat := 104
def codeK : Nat := 71
def codeR : Nat := 33
def synMask : Nat := 0x1ffffffff

def xRow : Nat → Nat
  | 0 => 0x6f98f97210fd441eb89bd66f8e
  | 1 => 0xc7fc9b74b142f0c0b8fb699d44
  | 2 => 0x67790cf7fa7c3d1664819cfcec
  | 3 => 0x11b668859ac8906a54f0897f24
  | 4 => 0x4276ea0e304ca4ac0432e88d99
  | 5 => 0x393257ce2c5ba34fbf1ec63607
  | 6 => 0x8b974ba7c04a54df7588d3967f
  | 7 => 0x8fa33fdf65af4cd36f52487861
  | 8 => 0x292cf04a5a999a73182d24a275
  | 9 => 0xf209af6348c8997ba1b35f759
  | 10 => 0xb8cb0702fb909be074d25e6139
  | 11 => 0x9157a06c0fa054d18cb819ae7f
  | 12 => 0xde9465c38e769dcd784b9476b0
  | 13 => 0xad42880c6d1b43602facf4005d
  | 14 => 0xf6dd719ff1daa83421b4541ae0
  | 15 => 0x9031750bdacd11a637e2517580
  | 16 => 0xfdb5fbbdadc174a2fe5eb35f6e
  | 17 => 0xa09732435dbdf30cd7d751849
  | 18 => 0xaadbb18c79956b9c5f37b19e3b
  | 19 => 0x28a7a5cba0890bbfe0fc00fa2e
  | 20 => 0xd4efac9d921f9b0ae31748fec6
  | 21 => 0x74463d2acb4c4a95f452499989
  | 22 => 0x36b92becfb27394835fe7bfa12
  | 23 => 0xcd111719b148891424da14fd5
  | 24 => 0xed8e493656c9923993e6f706e2
  | 25 => 0xd4c237938c9cfa0f5d2e3a18ba
  | 26 => 0x2184346725e9b14c6f69088e3f
  | 27 => 0x9d696c20e4da1576fd7c7ff136
  | 28 => 0x2d83d682213927571562d581d2
  | 29 => 0xf8a2ab1818f164f9640cc7ae3d
  | 30 => 0x1be479547eebe70a84a7cc9f37
  | 31 => 0x7655b3adbec5a38cd5018b5c1e
  | 32 => 0x2c1186c66a6a828ae0afc09132
  | _ => 0

def zRow : Nat → Nat
  | 0 => 0x4f54503ec56cf56bfbb3608554
  | 1 => 0xd25d4ae4a8115019410100ec6e
  | 2 => 0x3227bc21fe5f3ce44807351a86
  | 3 => 0x57fe1f78ae3790c1027724c7c0
  | 4 => 0x69b701912293585010ba7dd81f
  | 5 => 0x30996f8ce2b1d78003fd63297c
  | 6 => 0x20d737871e445cc9c29ec3616
  | 7 => 0x12509bd788f128ec95e91ca962
  | 8 => 0x6e8edd40f359992340323f13b8
  | 9 => 0xd71da07b0c1aad1cbadc834ab9
  | 10 => 0x555922ab2b6bd9e47a7df7c881
  | 11 => 0xc22623fe24114576b6f984e482
  | 12 => 0xb98d226fdaec2a891315813019
  | 13 => 0xc36ab02a3f9a2f77e6ec932af3
  | 14 => 0xdddcaba1672c9c7f7a3bd8aac
  | 15 => 0x541921276c04e330e0fd0b3622
  | 16 => 0x3d08bbcc69c1fc10298072da29
  | 17 => 0x2d58f4707a85b817411c21c85d
  | 18 => 0xb9412a5cd802f2afe4d58a915e
  | 19 => 0xb1899b68dca4e33109aa7d0405
  | 20 => 0x8817adec8b7802ca43fb850b2a
  | 21 => 0x2906443d90616c0f064c60443
  | 22 => 0x4963dfd6627f2c542c22858842
  | 23 => 0x47e0a1f95f2941e6a113d7712d
  | 24 => 0xd5f39a1f2dd98c7881e21c7eb3
  | 25 => 0x9fb75bfbde9ce9374e1c48baad
  | 26 => 0x15d73ff476875b56dfdaad39fd
  | 27 => 0x5886bcd065f8489175a20dae6d
  | 28 => 0x5e73bc9ef40939932bf64580b0
  | 29 => 0xe54a35952ba35da447c2fb448b
  | 30 => 0x124d9681cc2249b6b42797994c
  | 31 => 0x19d7904bb4c3ed8422dd4ec89
  | 32 => 0xa76fcb7132420a7b942b0ddf8d
  | _ => 0

def G_code : Fin 33 → Pauli 104 := fun i =>
  (fun q => Nat.testBit (xRow i.val) q.val, fun q => Nat.testBit (zRow i.val) q.val)

def synTbl_code : Nat := 0x10809c6c0158afe6148c70e80935e3fe18a33150171ce0578da5589d0476adaca4b200f11345abe25433a9c770a0be1b2d5d63d866f0bcc79bf08695d444558e56b1d9bf172879bc1e384e4b99e461808ca5af52a02bcffd672efb17404afbf4f9eec32f87505f33beeaa65a3ea144e37ee4113acab46c16bae33245dee66ae88d0b3077d13c0281c8bfb8f626031761fd2e658d77e95db26d04ab2283f802fddaa1652040ac539595ae7082dafc31b01790667859f13f50291c27c18d596637f3313aeb9acece9c64897d80e9589d676d8e13b6c320345903d179c13120b194b219ff5dcffb332bcb7be6414f6713735a9f0e8dfe96439bf62c637134b8916fe7d7506bac4952b111e3894a43e3900963d439686364860de5474d5ceaa29b2e8db8fbf538f4db313f1ec8c1e5ec92ea9761fb4532c8946e00db44c81ba7877f8de562de7d0211bc6148f069afe4fae2b842f18e450a1e7f8c95b2b3e097d9503ef4d804e75f9a6e005e4bbc5576afe5aaacc51c1120a5d22e51afea1360fe81f29ca32c21a674332c7412d2858c5c5e1457cea27348f046be2f16e9434964e5c42f77c8b2984332f23b89ecd6dbd43ad7ebbbc5b2db875b1c7f2d5ce289015a0ba2f172de9638efeda392117a15acf033aa02fc4750699c8ba0c383e13a19a6d2753c5eab24e18539db20953624a82c004ff797787e7c48bc2cc3c0c8e50b75ed23d07fc4a8aae2c726131b2e880310a68d854e918e30f4d8ea59d49416a0d77dc4ead4f8af9d71fea6f40dc14093c05b082f49295433548268b0d85bfa90a4e1c56464661c604e560fbd57e86846b861b7dc49d9013e3c92b9d00c3f1ca41955c960622728c33746e6399902bcacdec8a806c924fb2855dba4c3883d4e7539684e0a7ffdbd2010017f2bc27fd0dde51b2c46560780318d550b0953295c0a5403a67c4a41843cb020556b2ca2b717ad890ed11dec35819ca3ed056cf693e2d153b37360a26e3c403deac2f8366ed2a1d22745217ca31638cad85f372f0eb8e6b92f17be975424664802baf3ae083ce04504b0df1d579629e2cd275336337620323fabb2b43307db5696690194d335758cea06f82341ce2168c9fe0e2e49d8511d1693ab060113e397aebf14cc571b7283dd270639a58f3edce58e5ee01eba2e4dd26d965dae9840bda2184e3de607039dd185924191720478878fe67acfcb72234602ce1772240b2b4540b6107e295166d821a7d5b83807b36a1477c5506fea0a476278f477aac451be74441deb948a1a9a5754218d8138ebe9dd235d978edf90f74e8c1021fd3aec2d2d3e72a8d1959397659db1e186abbc373f3ae196bdf612069135b160bab75ebaa6eb2d677dd8411d020167f4712584c1f8129b9df15714e3df8c2983eb93d1f90397b7c1057972e4f3595482388bf3199bc178e4624240b457d7d674de886d1ff915c312cb29e17ccd4e6738064f4bc33074349f475f279027725eefc26ee32f928d05568208c260a5a720e29ebebf2e79e292af9b5ee68a63b47cdbe3e05ab7691d326e52b5312e88d9968dd0c1870d29f609d3c50b13f5a8f80b8e246fd21dd729ff4bba8f0b22a929ac2e29737fa44ff3d4d9ada997a2468e5959a7fd4944425dbb32e094cbbab6d30b11e34c0e1ac3d956286186e89280353a4b0bf1909d8680aedc01bc30bbea96da11936bc626331055dc272f9bade1abb981f91e3a2f5e10610ffb10fd402a0c66e348b87d675317972afba5d4ccb442ed230ec99296fa747203bff8a682dfbeba10c22174a8d6e5868cf019298bfc35f566c2000000000

def pivCols : Fin 33 → Fin 104 × Bool := fun j => match j.val with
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
  | 0 => 0xe9ce8032
  | 1 => 0x4735d784
  | 2 => 0x1420aa4c7
  | 3 => 0xceb2140c
  | 4 => 0xcd01c0b
  | 5 => 0x1e83afae9
  | 6 => 0xa9943479
  | 7 => 0x1e29bb6de
  | 8 => 0x908e8521
  | 9 => 0x707b5692
  | 10 => 0x13c71f413
  | 11 => 0x1edec6073
  | 12 => 0x9d362c8a
  | 13 => 0x1f6452293
  | 14 => 0x162a8d2ea
  | 15 => 0xd16baa3b
  | 16 => 0xc45cca4b
  | 17 => 0x1f8c1c6d4
  | 18 => 0xcf12a6f3
  | 19 => 0x1672d5ef5
  | 20 => 0x970a9b26
  | 21 => 0x16c116445
  | 22 => 0x83b1ba1a
  | 23 => 0x18e2a2813
  | 24 => 0x1c03712d7
  | 25 => 0x137f338d0
  | 26 => 0x3b5dba25
  | 27 => 0x1e21d1e01
  | 28 => 0x1638048f9
  | 29 => 0xb9b5d11
  | 30 => 0x1804b1f8e
  | 31 => 0x578873cd
  | 32 => 0x7cf379ea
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

end QEC104_71_7
