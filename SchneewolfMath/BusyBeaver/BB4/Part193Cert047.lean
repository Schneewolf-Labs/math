import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c4958M : Machine 4 := unpackMachine4 9006663497
noncomputable def c4958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c3f233f80f100c0cfcf0c4c3d
noncomputable def c4958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4958t⟩
theorem c4958t_closed : every (GhostNGram.checkLocal c4958M c4958S 1) c4958t.values = true := by
  decide +kernel
noncomputable def c4958 : VerifiedNonhalting4 := ⟨c4958M,
  GhostNGram.check_neverHalts c4958M c4958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4958t_closed)⟩
noncomputable def c4959M : Machine 4 := unpackMachine4 9013063497
noncomputable def c4959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff133c7cf10fc4ffcf0c4cfc00c03f00ff00f1
noncomputable def c4959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccf33f83fe0cf4f3d0fc8ffe
noncomputable def c4959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c4959tl c4959tr
noncomputable def c4959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4959t⟩
theorem c4959tl_closed : every (GhostNGram.checkLocal c4959M c4959S 1) c4959tl.values = true := by
  decide +kernel
theorem c4959tr_closed : every (GhostNGram.checkLocal c4959M c4959S 1) c4959tr.values = true := by
  decide +kernel
theorem c4959t_closed : every (GhostNGram.checkLocal c4959M c4959S 1) c4959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c4959tl c4959tr (by decide +kernel) c4959tl_closed c4959tr_closed
noncomputable def c4959 : VerifiedNonhalting4 := ⟨c4959M,
  GhostNGram.check_neverHalts c4959M c4959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4959t_closed)⟩
noncomputable def c4960M : Machine 4 := unpackMachine4 9016263497
noncomputable def c4960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33fbcfefff43fd3ff43f233f4c3df0f7c3100c0cfc03c7cfd
noncomputable def c4960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4960t⟩
theorem c4960t_closed : every (GhostNGram.checkLocal c4960M c4960S 1) c4960t.values = true := by
  decide +kernel
noncomputable def c4960 : VerifiedNonhalting4 := ⟨c4960M,
  GhostNGram.check_neverHalts c4960M c4960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4960t_closed)⟩
noncomputable def c4961M : Machine 4 := unpackMachine4 9019463497
noncomputable def c4961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33c3fe0fc8cfe3ff8c3df3c7ff1f0c403033f0ffc03c4f3d
noncomputable def c4961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4961t⟩
theorem c4961t_closed : every (GhostNGram.checkLocal c4961M c4961S 1) c4961t.values = true := by
  decide +kernel
noncomputable def c4961 : VerifiedNonhalting4 := ⟨c4961M,
  GhostNGram.check_neverHalts c4961M c4961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4961t_closed)⟩
noncomputable def c4962M : Machine 4 := unpackMachine4 8965071497
noncomputable def c4962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3dc0f4c3df3c70f133c403df3f30fc33f3c3000c303003f00f1
noncomputable def c4962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f3f383cecf3bfceffcb3f23fcbc32f3f4c320fcbc0e
noncomputable def c4962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4962tl c4962tr
noncomputable def c4962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4962t⟩
theorem c4962tl_closed : every (GhostNGram.checkLocal c4962M c4962S 1) c4962tl.values = true := by
  decide +kernel
theorem c4962tr_closed : every (GhostNGram.checkLocal c4962M c4962S 1) c4962tr.values = true := by
  decide +kernel
theorem c4962t_closed : every (GhostNGram.checkLocal c4962M c4962S 1) c4962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4962tl c4962tr (by decide +kernel) c4962tl_closed c4962tr_closed
noncomputable def c4962 : VerifiedNonhalting4 := ⟨c4962M,
  GhostNGram.check_neverHalts c4962M c4962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4962t_closed)⟩
noncomputable def c4963M : Machine 4 := unpackMachine4 8971471497
noncomputable def c4963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f70f130f7c3d33f3cfc00c0c30f0c00f1
noncomputable def c4963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fff2303bc0e0fcb3f2f3f7032f0c8ff2
noncomputable def c4963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4963tl c4963tr
noncomputable def c4963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4963t⟩
theorem c4963tl_closed : every (GhostNGram.checkLocal c4963M c4963S 1) c4963tl.values = true := by
  decide +kernel
theorem c4963tr_closed : every (GhostNGram.checkLocal c4963M c4963S 1) c4963tr.values = true := by
  decide +kernel
theorem c4963t_closed : every (GhostNGram.checkLocal c4963M c4963S 1) c4963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4963tl c4963tr (by decide +kernel) c4963tl_closed c4963tr_closed
noncomputable def c4963 : VerifiedNonhalting4 := ⟨c4963M,
  GhostNGram.check_neverHalts c4963M c4963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4963t_closed)⟩
noncomputable def c4964M : Machine 4 := unpackMachine4 8984271497
noncomputable def c4964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03bc0ff3f7c320fc8c3df0f4cfc00c3c3003c4cfd
noncomputable def c4964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4964t⟩
theorem c4964t_closed : every (GhostNGram.checkLocal c4964M c4964S 1) c4964t.values = true := by
  decide +kernel
noncomputable def c4964 : VerifiedNonhalting4 := ⟨c4964M,
  GhostNGram.check_neverHalts c4964M c4964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4964t_closed)⟩
noncomputable def c4965M : Machine 4 := unpackMachine4 8987471497
noncomputable def c4965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f4cfc00c0c30f0c00f1
noncomputable def c4965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc0ef0383f2f3f4032f0c800e
noncomputable def c4965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4965tl c4965tr
noncomputable def c4965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4965t⟩
theorem c4965tl_closed : every (GhostNGram.checkLocal c4965M c4965S 1) c4965tl.values = true := by
  decide +kernel
theorem c4965tr_closed : every (GhostNGram.checkLocal c4965M c4965S 1) c4965tr.values = true := by
  decide +kernel
theorem c4965t_closed : every (GhostNGram.checkLocal c4965M c4965S 1) c4965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4965tl c4965tr (by decide +kernel) c4965tl_closed c4965tr_closed
noncomputable def c4965 : VerifiedNonhalting4 := ⟨c4965M,
  GhostNGram.check_neverHalts c4965M c4965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4965t_closed)⟩
noncomputable def c4966M : Machine 4 := unpackMachine4 8990671497
noncomputable def c4966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff038c0ff0cbcfd30c83f2f0f403d30f4cfc00c3c3003c4cfd
noncomputable def c4966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4966t⟩
theorem c4966t_closed : every (GhostNGram.checkLocal c4966M c4966S 1) c4966t.values = true := by
  decide +kernel
noncomputable def c4966 : VerifiedNonhalting4 := ⟨c4966M,
  GhostNGram.check_neverHalts c4966M c4966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4966t_closed)⟩
noncomputable def c4967M : Machine 4 := unpackMachine4 8997071497
noncomputable def c4967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc0ff3f7c320fc8c3df0f4cfc00c3c3003c4cfd
noncomputable def c4967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4967t⟩
theorem c4967t_closed : every (GhostNGram.checkLocal c4967M c4967S 1) c4967t.values = true := by
  decide +kernel
noncomputable def c4967 : VerifiedNonhalting4 := ⟨c4967M,
  GhostNGram.check_neverHalts c4967M c4967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4967t_closed)⟩
noncomputable def c4968M : Machine 4 := unpackMachine4 9000271497
noncomputable def c4968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33fbcfe0fcbcfdf0cbc3ef0f40f130f4cfc00c3c30f0c4cfd
noncomputable def c4968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4968t⟩
theorem c4968t_closed : every (GhostNGram.checkLocal c4968M c4968S 1) c4968t.values = true := by
  decide +kernel
noncomputable def c4968 : VerifiedNonhalting4 := ⟨c4968M,
  GhostNGram.check_neverHalts c4968M c4968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4968t_closed)⟩
noncomputable def c4969M : Machine 4 := unpackMachine4 9003471497
noncomputable def c4969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc0ff3f7c320fc8c3df0f4cfc00c3c3003c4cfd
noncomputable def c4969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4969t⟩
theorem c4969t_closed : every (GhostNGram.checkLocal c4969M c4969S 1) c4969t.values = true := by
  decide +kernel
noncomputable def c4969 : VerifiedNonhalting4 := ⟨c4969M,
  GhostNGram.check_neverHalts c4969M c4969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4969t_closed)⟩
noncomputable def c4970M : Machine 4 := unpackMachine4 9013071497
noncomputable def c4970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef03fc3233f7cfd0fc80f130f4cfc00c3c30f3f3c3d
noncomputable def c4970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4970t⟩
theorem c4970t_closed : every (GhostNGram.checkLocal c4970M c4970S 1) c4970t.values = true := by
  decide +kernel
noncomputable def c4970 : VerifiedNonhalting4 := ⟨c4970M,
  GhostNGram.check_neverHalts c4970M c4970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4970t_closed)⟩
noncomputable def c4971M : Machine 4 := unpackMachine4 9016271497
noncomputable def c4971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc0ff3f7c320fc8c3df0f4cfc00c3c3003c4cfd
noncomputable def c4971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4971t⟩
theorem c4971t_closed : every (GhostNGram.checkLocal c4971M c4971S 1) c4971t.values = true := by
  decide +kernel
noncomputable def c4971 : VerifiedNonhalting4 := ⟨c4971M,
  GhostNGram.check_neverHalts c4971M c4971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4971t_closed)⟩
noncomputable def c4972M : Machine 4 := unpackMachine4 9019471497
noncomputable def c4972tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xedd80186dd0000000ca04003800a6bd3b771ac6f536dda631bd4000f1ac6f536ddc6b1bd4000e98c6f50edd8009bc4db760026f136dd800018000000000600edd8000180000e000de50edda631bd4
noncomputable def c4972tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x46b1a9edb6600012380002631a9e000158d4e080000065382000118d4e08ed9800048e01da000e7b4eddc6b86dddb771ae1b776dda6386dd000e98e1b74edda6386dd000f1ae1b75bb680039ed
noncomputable def c4972tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3770310297309) c4972tll c4972tlr
noncomputable def c4972trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x76c635de201da04c7789bb68131de26eda002633b6ddd6358b601da0026339bb68000de2000f58d62d8eddc6358b6db7718d62db6dd81318b6000e04c62d8edd81318b6000f18d62d8eddd6358b6
noncomputable def c4972trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1ef58d711dbbbd635c4701ef18d711c07b8131c476eee04c711dbbbc635c4701de000143c076c6b1aee6edb1ac6bb8076a631aee01db58d7789bb6d635de26eda98c6bb9bbb8000c27
noncomputable def c4972tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1904488963554) c4972trl c4972trr
noncomputable def c4972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31809605034) c4972tl c4972tr
noncomputable def c4972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xac6b18d6358a631026200240018000), (unpackWindows 6 3 5 0x36dd9dbb6eda03b40038000), c4972t⟩
theorem c4972tll_closed : every (GhostNGram.checkLocal c4972M c4972S 2) c4972tll.values = true := by
  decide +kernel
theorem c4972tlr_closed : every (GhostNGram.checkLocal c4972M c4972S 2) c4972tlr.values = true := by
  decide +kernel
theorem c4972tl_closed : every (GhostNGram.checkLocal c4972M c4972S 2) c4972tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3770310297309) c4972tll c4972tlr (by decide +kernel) c4972tll_closed c4972tlr_closed
theorem c4972trl_closed : every (GhostNGram.checkLocal c4972M c4972S 2) c4972trl.values = true := by
  decide +kernel
theorem c4972trr_closed : every (GhostNGram.checkLocal c4972M c4972S 2) c4972trr.values = true := by
  decide +kernel
theorem c4972tr_closed : every (GhostNGram.checkLocal c4972M c4972S 2) c4972tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1904488963554) c4972trl c4972trr (by decide +kernel) c4972trl_closed c4972trr_closed
theorem c4972t_closed : every (GhostNGram.checkLocal c4972M c4972S 2) c4972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31809605034) c4972tl c4972tr (by decide +kernel) c4972tl_closed c4972tr_closed
noncomputable def c4972 : VerifiedNonhalting4 := ⟨c4972M,
  GhostNGram.check_neverHalts c4972M c4972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4972t_closed)⟩
noncomputable def c4973M : Machine 4 := unpackMachine4 9153879497
noncomputable def c4973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f403dc0f4c3df3f00f100c0c3033f30f1
noncomputable def c4973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc03f00cc0fcfc8ff2c3f70320fcbff2
noncomputable def c4973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4973tl c4973tr
noncomputable def c4973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4973t⟩
theorem c4973tl_closed : every (GhostNGram.checkLocal c4973M c4973S 1) c4973tl.values = true := by
  decide +kernel
theorem c4973tr_closed : every (GhostNGram.checkLocal c4973M c4973S 1) c4973tr.values = true := by
  decide +kernel
theorem c4973t_closed : every (GhostNGram.checkLocal c4973M c4973S 1) c4973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4973tl c4973tr (by decide +kernel) c4973tl_closed c4973tr_closed
noncomputable def c4973 : VerifiedNonhalting4 := ⟨c4973M,
  GhostNGram.check_neverHalts c4973M c4973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4973t_closed)⟩
noncomputable def c4974M : Machine 4 := unpackMachine4 9217879497
noncomputable def c4974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc00fc03ffcb3f23fc8003f0f70f130f7cfc00c0cfc03c43f2
noncomputable def c4974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4974t⟩
theorem c4974t_closed : every (GhostNGram.checkLocal c4974M c4974S 1) c4974t.values = true := by
  decide +kernel
noncomputable def c4974 : VerifiedNonhalting4 := ⟨c4974M,
  GhostNGram.check_neverHalts c4974M c4974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4974t_closed)⟩
noncomputable def c4975M : Machine 4 := unpackMachine4 9537879497
noncomputable def c4975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff00c3f2300c00f30f40f100f4cfc00c0c3c00c40f2
noncomputable def c4975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4975t⟩
theorem c4975t_closed : every (GhostNGram.checkLocal c4975M c4975S 1) c4975t.values = true := by
  decide +kernel
noncomputable def c4975 : VerifiedNonhalting4 := ⟨c4975M,
  GhostNGram.check_neverHalts c4975M c4975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4975t_closed)⟩
noncomputable def c4976M : Machine 4 := unpackMachine4 9793879497
noncomputable def c4976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0ff3f7c320fc8c3df0f4cfc00c3c3003c4cfd
noncomputable def c4976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4976t⟩
theorem c4976t_closed : every (GhostNGram.checkLocal c4976M c4976S 1) c4976t.values = true := by
  decide +kernel
noncomputable def c4976 : VerifiedNonhalting4 := ⟨c4976M,
  GhostNGram.check_neverHalts c4976M c4976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4976t_closed)⟩
noncomputable def c4977M : Machine 4 := unpackMachine4 10177879497
noncomputable def c4977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c83f230f433d3cf4ffc0cc4f3c00c0c3c33f00f1
noncomputable def c4977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3fff3f03fcf3fccccf33fcff0f
noncomputable def c4977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c4977tl c4977tr
noncomputable def c4977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4977t⟩
theorem c4977tl_closed : every (GhostNGram.checkLocal c4977M c4977S 1) c4977tl.values = true := by
  decide +kernel
theorem c4977tr_closed : every (GhostNGram.checkLocal c4977M c4977S 1) c4977tr.values = true := by
  decide +kernel
theorem c4977t_closed : every (GhostNGram.checkLocal c4977M c4977S 1) c4977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c4977tl c4977tr (by decide +kernel) c4977tl_closed c4977tr_closed
noncomputable def c4977 : VerifiedNonhalting4 := ⟨c4977M,
  GhostNGram.check_neverHalts c4977M c4977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4977t_closed)⟩
noncomputable def c4978M : Machine 4 := unpackMachine4 8961895497
noncomputable def c4978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40f10fc4cfc00c00f003f0ffc
noncomputable def c4978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f3cf43f2303cf0f
noncomputable def c4978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c4978tl c4978tr
noncomputable def c4978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4978t⟩
theorem c4978tl_closed : every (GhostNGram.checkLocal c4978M c4978S 1) c4978tl.values = true := by
  decide +kernel
theorem c4978tr_closed : every (GhostNGram.checkLocal c4978M c4978S 1) c4978tr.values = true := by
  decide +kernel
theorem c4978t_closed : every (GhostNGram.checkLocal c4978M c4978S 1) c4978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c4978tl c4978tr (by decide +kernel) c4978tl_closed c4978tr_closed
noncomputable def c4978 : VerifiedNonhalting4 := ⟨c4978M,
  GhostNGram.check_neverHalts c4978M c4978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4978t_closed)⟩
noncomputable def c4979M : Machine 4 := unpackMachine4 8961903497
noncomputable def c4979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f03f43f2fc3c3f130f4ffc00c0cfc03c4f3d
noncomputable def c4979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4979t⟩
theorem c4979t_closed : every (GhostNGram.checkLocal c4979M c4979S 1) c4979t.values = true := by
  decide +kernel
noncomputable def c4979 : VerifiedNonhalting4 := ⟨c4979M,
  GhostNGram.check_neverHalts c4979M c4979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4979t_closed)⟩
noncomputable def c4980M : Machine 4 := unpackMachine4 8971511497
noncomputable def c4980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcef03c0320fc800e03c4c3d00c0c3033f00fd
noncomputable def c4980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4980t⟩
theorem c4980t_closed : every (GhostNGram.checkLocal c4980M c4980S 1) c4980t.values = true := by
  decide +kernel
noncomputable def c4980 : VerifiedNonhalting4 := ⟨c4980M,
  GhostNGram.check_neverHalts c4980M c4980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4980t_closed)⟩
noncomputable def c4981M : Machine 4 := unpackMachine4 8981111497
noncomputable def c4981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0fc80cef03c0f100c033033f0c3d
noncomputable def c4981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4981t⟩
theorem c4981t_closed : every (GhostNGram.checkLocal c4981M c4981S 1) c4981t.values = true := by
  decide +kernel
noncomputable def c4981 : VerifiedNonhalting4 := ⟨c4981M,
  GhostNGram.check_neverHalts c4981M c4981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4981t_closed)⟩
noncomputable def c4982M : Machine 4 := unpackMachine4 8987511497
noncomputable def c4982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33c0ce0cc83f2f03cf3d03c4c3d33f003033c0ff03ff03fd
noncomputable def c4982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4982t⟩
theorem c4982t_closed : every (GhostNGram.checkLocal c4982M c4982S 1) c4982t.values = true := by
  decide +kernel
noncomputable def c4982 : VerifiedNonhalting4 := ⟨c4982M,
  GhostNGram.check_neverHalts c4982M c4982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4982t_closed)⟩
noncomputable def c4983M : Machine 4 := unpackMachine4 9000311497
noncomputable def c4983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0fc80fe03c403033f0c3d
noncomputable def c4983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4983t⟩
theorem c4983t_closed : every (GhostNGram.checkLocal c4983M c4983S 1) c4983t.values = true := by
  decide +kernel
noncomputable def c4983 : VerifiedNonhalting4 := ⟨c4983M,
  GhostNGram.check_neverHalts c4983M c4983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4983t_closed)⟩
noncomputable def c4984M : Machine 4 := unpackMachine4 9003511497
noncomputable def c4984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f0f4cfdf3f40f100c3c3033f0c3d
noncomputable def c4984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0ff8ffefff8cfe30fbc3e03fbcfe
noncomputable def c4984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4984tl c4984tr
noncomputable def c4984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4984t⟩
theorem c4984tl_closed : every (GhostNGram.checkLocal c4984M c4984S 1) c4984tl.values = true := by
  decide +kernel
theorem c4984tr_closed : every (GhostNGram.checkLocal c4984M c4984S 1) c4984tr.values = true := by
  decide +kernel
theorem c4984t_closed : every (GhostNGram.checkLocal c4984M c4984S 1) c4984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4984tl c4984tr (by decide +kernel) c4984tl_closed c4984tr_closed
noncomputable def c4984 : VerifiedNonhalting4 := ⟨c4984M,
  GhostNGram.check_neverHalts c4984M c4984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4984t_closed)⟩
noncomputable def c4985M : Machine 4 := unpackMachine4 9013111497
noncomputable def c4985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03c3f203fbf0f30f40f10fc4cfc00c03f03ff0f3d
noncomputable def c4985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4985t⟩
theorem c4985t_closed : every (GhostNGram.checkLocal c4985M c4985S 1) c4985t.values = true := by
  decide +kernel
noncomputable def c4985 : VerifiedNonhalting4 := ⟨c4985M,
  GhostNGram.check_neverHalts c4985M c4985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4985t_closed)⟩
noncomputable def c4986M : Machine 4 := unpackMachine4 9016311497
noncomputable def c4986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f0fc80fefc3c3f130f4ffc00c0cfc03c4f3d
noncomputable def c4986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4986t⟩
theorem c4986t_closed : every (GhostNGram.checkLocal c4986M c4986S 1) c4986t.values = true := by
  decide +kernel
noncomputable def c4986 : VerifiedNonhalting4 := ⟨c4986M,
  GhostNGram.check_neverHalts c4986M c4986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4986t_closed)⟩
noncomputable def c4987M : Machine 4 := unpackMachine4 9019511497
noncomputable def c4987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0fc80fe03c403033f0c3d
noncomputable def c4987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4987t⟩
theorem c4987t_closed : every (GhostNGram.checkLocal c4987M c4987S 1) c4987t.values = true := by
  decide +kernel
noncomputable def c4987 : VerifiedNonhalting4 := ⟨c4987M,
  GhostNGram.check_neverHalts c4987M c4987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4987t_closed)⟩
noncomputable def c4988M : Machine 4 := unpackMachine4 9089919497
noncomputable def c4988tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33133f3cfcc0c4f3c00c0c3cf0f3f3c
noncomputable def c4988tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf7c3d0cf703d03c70f100f4c3d
noncomputable def c4988tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c4988tll c4988tlr
noncomputable def c4988trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cff2ffcbcf2fcf40f233c83f2
noncomputable def c4988trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333fc0f030ccc3f30ff0f
noncomputable def c4988tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c4988trl c4988trr
noncomputable def c4988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c4988tl c4988tr
noncomputable def c4988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4988t⟩
theorem c4988tll_closed : every (GhostNGram.checkLocal c4988M c4988S 1) c4988tll.values = true := by
  decide +kernel
theorem c4988tlr_closed : every (GhostNGram.checkLocal c4988M c4988S 1) c4988tlr.values = true := by
  decide +kernel
theorem c4988tl_closed : every (GhostNGram.checkLocal c4988M c4988S 1) c4988tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c4988tll c4988tlr (by decide +kernel) c4988tll_closed c4988tlr_closed
theorem c4988trl_closed : every (GhostNGram.checkLocal c4988M c4988S 1) c4988trl.values = true := by
  decide +kernel
theorem c4988trr_closed : every (GhostNGram.checkLocal c4988M c4988S 1) c4988trr.values = true := by
  decide +kernel
theorem c4988tr_closed : every (GhostNGram.checkLocal c4988M c4988S 1) c4988tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c4988trl c4988trr (by decide +kernel) c4988trl_closed c4988trr_closed
theorem c4988t_closed : every (GhostNGram.checkLocal c4988M c4988S 1) c4988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c4988tl c4988tr (by decide +kernel) c4988tl_closed c4988tr_closed
noncomputable def c4988 : VerifiedNonhalting4 := ⟨c4988M,
  GhostNGram.check_neverHalts c4988M c4988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4988t_closed)⟩
noncomputable def c4989M : Machine 4 := unpackMachine4 9345919497
noncomputable def c4989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff03ff0ffc0c3f2f00fcc330f433103c4f3c00c0c3c33f00f2
noncomputable def c4989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4989t⟩
theorem c4989t_closed : every (GhostNGram.checkLocal c4989M c4989S 1) c4989t.values = true := by
  decide +kernel
noncomputable def c4989 : VerifiedNonhalting4 := ⟨c4989M,
  GhostNGram.check_neverHalts c4989M c4989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4989t_closed)⟩
noncomputable def c4990M : Machine 4 := unpackMachine4 9409919497
noncomputable def c4990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fc0ffc3ff030fcbc03f30cf3d03c4c3d33f003030f0f3c0cc40f2
noncomputable def c4990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4990t⟩
theorem c4990t_closed : every (GhostNGram.checkLocal c4990M c4990S 1) c4990t.values = true := by
  decide +kernel
noncomputable def c4990 : VerifiedNonhalting4 := ⟨c4990M,
  GhostNGram.check_neverHalts c4990M c4990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4990t_closed)⟩
noncomputable def c4991M : Machine 4 := unpackMachine4 9537919497
noncomputable def c4991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc803d30f40f233f033100c0c3c3cf00f1
noncomputable def c4991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0f3c3ff0f030fcc3f00c303fc0cc0f
noncomputable def c4991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c4991tl c4991tr
noncomputable def c4991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4991t⟩
theorem c4991tl_closed : every (GhostNGram.checkLocal c4991M c4991S 1) c4991tl.values = true := by
  decide +kernel
theorem c4991tr_closed : every (GhostNGram.checkLocal c4991M c4991S 1) c4991tr.values = true := by
  decide +kernel
theorem c4991t_closed : every (GhostNGram.checkLocal c4991M c4991S 1) c4991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c4991tl c4991tr (by decide +kernel) c4991tl_closed c4991tr_closed
noncomputable def c4991 : VerifiedNonhalting4 := ⟨c4991M,
  GhostNGram.check_neverHalts c4991M c4991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4991t_closed)⟩
noncomputable def c4992M : Machine 4 := unpackMachine4 9665919497
noncomputable def c4992tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c4992tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d30f7c3d0cf4331f3f0ffcfff00f1
noncomputable def c4992tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c4992tll c4992tlr
noncomputable def c4992trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30fcbc33fccfffd33f7cfd3ff40f2
noncomputable def c4992trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cfffcfc0ffc3cccf
noncomputable def c4992tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c4992trl c4992trr
noncomputable def c4992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c4992tl c4992tr
noncomputable def c4992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4992t⟩
theorem c4992tll_closed : every (GhostNGram.checkLocal c4992M c4992S 1) c4992tll.values = true := by
  decide +kernel
theorem c4992tlr_closed : every (GhostNGram.checkLocal c4992M c4992S 1) c4992tlr.values = true := by
  decide +kernel
theorem c4992tl_closed : every (GhostNGram.checkLocal c4992M c4992S 1) c4992tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c4992tll c4992tlr (by decide +kernel) c4992tll_closed c4992tlr_closed
theorem c4992trl_closed : every (GhostNGram.checkLocal c4992M c4992S 1) c4992trl.values = true := by
  decide +kernel
theorem c4992trr_closed : every (GhostNGram.checkLocal c4992M c4992S 1) c4992trr.values = true := by
  decide +kernel
theorem c4992tr_closed : every (GhostNGram.checkLocal c4992M c4992S 1) c4992tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c4992trl c4992trr (by decide +kernel) c4992trl_closed c4992trr_closed
theorem c4992t_closed : every (GhostNGram.checkLocal c4992M c4992S 1) c4992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c4992tl c4992tr (by decide +kernel) c4992tl_closed c4992tr_closed
noncomputable def c4992 : VerifiedNonhalting4 := ⟨c4992M,
  GhostNGram.check_neverHalts c4992M c4992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4992t_closed)⟩
noncomputable def c4993M : Machine 4 := unpackMachine4 9729919497
noncomputable def c4993tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc3d0ccf4303dfc0f43c3d0f3f00331000c0333c0c3f000f1
noncomputable def c4993tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3f33cf30f0033cf0cf3f3ccf00f033c803f23c3ccfc0f
noncomputable def c4993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c4993tl c4993tr
noncomputable def c4993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c4993t⟩
theorem c4993tl_closed : every (GhostNGram.checkLocal c4993M c4993S 2) c4993tl.values = true := by
  decide +kernel
theorem c4993tr_closed : every (GhostNGram.checkLocal c4993M c4993S 2) c4993tr.values = true := by
  decide +kernel
theorem c4993t_closed : every (GhostNGram.checkLocal c4993M c4993S 2) c4993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c4993tl c4993tr (by decide +kernel) c4993tl_closed c4993tr_closed
noncomputable def c4993 : VerifiedNonhalting4 := ⟨c4993M,
  GhostNGram.check_neverHalts c4993M c4993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4993t_closed)⟩
noncomputable def c4994M : Machine 4 := unpackMachine4 9857919497
noncomputable def c4994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3d30f7c3d0cf433103c4f3c00c0c3c33f003d
noncomputable def c4994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3c3ff0f033fcf3303ff330fcbc3303cfc0f
noncomputable def c4994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4994tl c4994tr
noncomputable def c4994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4994t⟩
theorem c4994tl_closed : every (GhostNGram.checkLocal c4994M c4994S 1) c4994tl.values = true := by
  decide +kernel
theorem c4994tr_closed : every (GhostNGram.checkLocal c4994M c4994S 1) c4994tr.values = true := by
  decide +kernel
theorem c4994t_closed : every (GhostNGram.checkLocal c4994M c4994S 1) c4994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4994tl c4994tr (by decide +kernel) c4994tl_closed c4994tr_closed
noncomputable def c4994 : VerifiedNonhalting4 := ⟨c4994M,
  GhostNGram.check_neverHalts c4994M c4994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4994t_closed)⟩
noncomputable def c4995M : Machine 4 := unpackMachine4 9985919497
noncomputable def c4995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d0cc40f130f4cfc00c0c3c3cf0ffc
noncomputable def c4995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33ff0f033fcf30fcbc33fccfc0f
noncomputable def c4995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4995tl c4995tr
noncomputable def c4995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4995t⟩
theorem c4995tl_closed : every (GhostNGram.checkLocal c4995M c4995S 1) c4995tl.values = true := by
  decide +kernel
theorem c4995tr_closed : every (GhostNGram.checkLocal c4995M c4995S 1) c4995tr.values = true := by
  decide +kernel
theorem c4995t_closed : every (GhostNGram.checkLocal c4995M c4995S 1) c4995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4995tl c4995tr (by decide +kernel) c4995tl_closed c4995tr_closed
noncomputable def c4995 : VerifiedNonhalting4 := ⟨c4995M,
  GhostNGram.check_neverHalts c4995M c4995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4995t_closed)⟩
noncomputable def c4996M : Machine 4 := unpackMachine4 10049919497
noncomputable def c4996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd3ff40f130f4f3d33f0ffc00c0c3c3cf0331
noncomputable def c4996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfff3ff0f033fccff3cfff30fcbc33fccfc0f
noncomputable def c4996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4996tl c4996tr
noncomputable def c4996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4996t⟩
theorem c4996tl_closed : every (GhostNGram.checkLocal c4996M c4996S 1) c4996tl.values = true := by
  decide +kernel
theorem c4996tr_closed : every (GhostNGram.checkLocal c4996M c4996S 1) c4996tr.values = true := by
  decide +kernel
theorem c4996t_closed : every (GhostNGram.checkLocal c4996M c4996S 1) c4996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4996tl c4996tr (by decide +kernel) c4996tl_closed c4996tr_closed
noncomputable def c4996 : VerifiedNonhalting4 := ⟨c4996M,
  GhostNGram.check_neverHalts c4996M c4996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4996t_closed)⟩
noncomputable def c4997M : Machine 4 := unpackMachine4 10177919497
noncomputable def c4997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c83f230f433d3cf4ffc0cc4f3c00c0c3c33f00f1
noncomputable def c4997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf033cccff33fff3f03fcf3fccc0f30fcff0f
noncomputable def c4997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c4997tl c4997tr
noncomputable def c4997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4997t⟩
theorem c4997tl_closed : every (GhostNGram.checkLocal c4997M c4997S 1) c4997tl.values = true := by
  decide +kernel
theorem c4997tr_closed : every (GhostNGram.checkLocal c4997M c4997S 1) c4997tr.values = true := by
  decide +kernel
theorem c4997t_closed : every (GhostNGram.checkLocal c4997M c4997S 1) c4997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c4997tl c4997tr (by decide +kernel) c4997tl_closed c4997tr_closed
noncomputable def c4997 : VerifiedNonhalting4 := ⟨c4997M,
  GhostNGram.check_neverHalts c4997M c4997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4997t_closed)⟩
noncomputable def c4998M : Machine 4 := unpackMachine4 10244967497
noncomputable def c4998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f0038c0e0f380f133c40fc00c303033f03f2
noncomputable def c4998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4998t⟩
theorem c4998t_closed : every (GhostNGram.checkLocal c4998M c4998S 1) c4998t.values = true := by
  decide +kernel
noncomputable def c4998 : VerifiedNonhalting4 := ⟨c4998M,
  GhostNGram.check_neverHalts c4998M c4998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4998t_closed)⟩
noncomputable def c4999M : Machine 4 := unpackMachine4 10376167497
noncomputable def c4999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc0f0fc8c0ef0380f133c8cfc00c3c3cc0c7cf2
noncomputable def c4999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4999t⟩
theorem c4999t_closed : every (GhostNGram.checkLocal c4999M c4999S 1) c4999t.values = true := by
  decide +kernel
noncomputable def c4999 : VerifiedNonhalting4 := ⟨c4999M,
  GhostNGram.check_neverHalts c4999M c4999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4999t_closed)⟩
noncomputable def c5000M : Machine 4 := unpackMachine4 10504167497
noncomputable def c5000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203c70f133cbcfc00c3c3c33f3031
noncomputable def c5000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f000f003f00cc0ecfc8ff2ffcbc0e
noncomputable def c5000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5000tl c5000tr
noncomputable def c5000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5000t⟩
theorem c5000tl_closed : every (GhostNGram.checkLocal c5000M c5000S 1) c5000tl.values = true := by
  decide +kernel
theorem c5000tr_closed : every (GhostNGram.checkLocal c5000M c5000S 1) c5000tr.values = true := by
  decide +kernel
theorem c5000t_closed : every (GhostNGram.checkLocal c5000M c5000S 1) c5000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5000tl c5000tr (by decide +kernel) c5000tl_closed c5000tr_closed
noncomputable def c5000 : VerifiedNonhalting4 := ⟨c5000M,
  GhostNGram.check_neverHalts c5000M c5000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5000t_closed)⟩
noncomputable def c5001M : Machine 4 := unpackMachine4 10824167497
noncomputable def c5001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cb03103c4cfc00c0c3cf0f0031
noncomputable def c5001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc03303cc0ef3c83f2003bc0e
noncomputable def c5001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c5001tl c5001tr
noncomputable def c5001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5001t⟩
theorem c5001tl_closed : every (GhostNGram.checkLocal c5001M c5001S 1) c5001tl.values = true := by
  decide +kernel
theorem c5001tr_closed : every (GhostNGram.checkLocal c5001M c5001S 1) c5001tr.values = true := by
  decide +kernel
theorem c5001t_closed : every (GhostNGram.checkLocal c5001M c5001S 1) c5001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c5001tl c5001tr (by decide +kernel) c5001tl_closed c5001tr_closed
noncomputable def c5001 : VerifiedNonhalting4 := ⟨c5001M,
  GhostNGram.check_neverHalts c5001M c5001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5001t_closed)⟩
noncomputable def c5002M : Machine 4 := unpackMachine4 11464167497
noncomputable def c5002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0f133cbcf2f3f303100c3c3c33f00f1
noncomputable def c5002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33f03cccf0c38f0effc8c0ef03bf0e
noncomputable def c5002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5002tl c5002tr
noncomputable def c5002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5002t⟩
theorem c5002tl_closed : every (GhostNGram.checkLocal c5002M c5002S 1) c5002tl.values = true := by
  decide +kernel
theorem c5002tr_closed : every (GhostNGram.checkLocal c5002M c5002S 1) c5002tr.values = true := by
  decide +kernel
theorem c5002t_closed : every (GhostNGram.checkLocal c5002M c5002S 1) c5002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5002tl c5002tr (by decide +kernel) c5002tl_closed c5002tr_closed
noncomputable def c5002 : VerifiedNonhalting4 := ⟨c5002M,
  GhostNGram.check_neverHalts c5002M c5002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5002t_closed)⟩
noncomputable def c5003M : Machine 4 := unpackMachine4 10251391497
noncomputable def c5003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c40cdc337cfc00c0c3033f00f1
noncomputable def c5003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc0ef03bff20fcb3f23fc800e
noncomputable def c5003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c5003tl c5003tr
noncomputable def c5003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5003t⟩
theorem c5003tl_closed : every (GhostNGram.checkLocal c5003M c5003S 1) c5003tl.values = true := by
  decide +kernel
theorem c5003tr_closed : every (GhostNGram.checkLocal c5003M c5003S 1) c5003tr.values = true := by
  decide +kernel
theorem c5003t_closed : every (GhostNGram.checkLocal c5003M c5003S 1) c5003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c5003tl c5003tr (by decide +kernel) c5003tl_closed c5003tr_closed
noncomputable def c5003 : VerifiedNonhalting4 := ⟨c5003M,
  GhostNGram.check_neverHalts c5003M c5003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5003t_closed)⟩
noncomputable def c5004M : Machine 4 := unpackMachine4 10251399497
noncomputable def c5004tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c40cdc337cfc00c0c3033f00f1
noncomputable def c5004tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc0e003fff20fcb3f23fc8c0e
noncomputable def c5004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c5004tl c5004tr
noncomputable def c5004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5004t⟩
theorem c5004tl_closed : every (GhostNGram.checkLocal c5004M c5004S 1) c5004tl.values = true := by
  decide +kernel
theorem c5004tr_closed : every (GhostNGram.checkLocal c5004M c5004S 1) c5004tr.values = true := by
  decide +kernel
theorem c5004t_closed : every (GhostNGram.checkLocal c5004M c5004S 1) c5004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c5004tl c5004tr (by decide +kernel) c5004tl_closed c5004tr_closed
noncomputable def c5004 : VerifiedNonhalting4 := ⟨c5004M,
  GhostNGram.check_neverHalts c5004M c5004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5004t_closed)⟩
noncomputable def c5005M : Machine 4 := unpackMachine4 10251415497
noncomputable def c5005tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1033c430fcccfc33ff00f3f03f30cc3c00330000c330300ccc33cf0
noncomputable def c5005tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3cff0f0c0383c0e3c03cc33233cc8cfcd03334c3cd300c803f2
noncomputable def c5005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c5005tl c5005tr
noncomputable def c5005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c5005t⟩
theorem c5005tl_closed : every (GhostNGram.checkLocal c5005M c5005S 2) c5005tl.values = true := by
  decide +kernel
theorem c5005tr_closed : every (GhostNGram.checkLocal c5005M c5005S 2) c5005tr.values = true := by
  decide +kernel
theorem c5005t_closed : every (GhostNGram.checkLocal c5005M c5005S 2) c5005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c5005tl c5005tr (by decide +kernel) c5005tl_closed c5005tr_closed
noncomputable def c5005 : VerifiedNonhalting4 := ⟨c5005M,
  GhostNGram.check_neverHalts c5005M c5005S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5005t_closed)⟩
noncomputable def c5006M : Machine 4 := unpackMachine4 10251431497
noncomputable def c5006t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0e3c03c03f2300c833320c03800f130334f0f0000c330300c3f033cd
noncomputable def c5006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c5006t⟩
theorem c5006t_closed : every (GhostNGram.checkLocal c5006M c5006S 2) c5006t.values = true := by
  decide +kernel
noncomputable def c5006 : VerifiedNonhalting4 := ⟨c5006M,
  GhostNGram.check_neverHalts c5006M c5006S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5006t_closed)⟩
noncomputable def c5007M : Machine 4 := unpackMachine4 10251463497
noncomputable def c5007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd00cb0f130f40fdf3f3c3100c0c3033f00f1
noncomputable def c5007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc0e333bcceffcb00e0fcb3f23fc8c0e
noncomputable def c5007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c5007tl c5007tr
noncomputable def c5007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5007t⟩
theorem c5007tl_closed : every (GhostNGram.checkLocal c5007M c5007S 1) c5007tl.values = true := by
  decide +kernel
theorem c5007tr_closed : every (GhostNGram.checkLocal c5007M c5007S 1) c5007tr.values = true := by
  decide +kernel
theorem c5007t_closed : every (GhostNGram.checkLocal c5007M c5007S 1) c5007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c5007tl c5007tr (by decide +kernel) c5007tl_closed c5007tr_closed
noncomputable def c5007 : VerifiedNonhalting4 := ⟨c5007M,
  GhostNGram.check_neverHalts c5007M c5007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5007t_closed)⟩
noncomputable def c5008M : Machine 4 := unpackMachine4 10251471497
noncomputable def c5008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc0ef038ff20fcb3f2ffcb0fdc3c40fdf3f003030c0cfc03c7032
noncomputable def c5008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5008t⟩
theorem c5008t_closed : every (GhostNGram.checkLocal c5008M c5008S 1) c5008t.values = true := by
  decide +kernel
noncomputable def c5008 : VerifiedNonhalting4 := ⟨c5008M,
  GhostNGram.check_neverHalts c5008M c5008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5008t_closed)⟩
noncomputable def c5009M : Machine 4 := unpackMachine4 10251479497
noncomputable def c5009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80fdc3f4032f3f00f100c0c3033f30f1
noncomputable def c5009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f303bc0e303c00ecfc8ff2ffcb00e
noncomputable def c5009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5009tl c5009tr
noncomputable def c5009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5009t⟩
theorem c5009tl_closed : every (GhostNGram.checkLocal c5009M c5009S 1) c5009tl.values = true := by
  decide +kernel
theorem c5009tr_closed : every (GhostNGram.checkLocal c5009M c5009S 1) c5009tr.values = true := by
  decide +kernel
theorem c5009t_closed : every (GhostNGram.checkLocal c5009M c5009S 1) c5009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5009tl c5009tr (by decide +kernel) c5009tl_closed c5009tr_closed
noncomputable def c5009 : VerifiedNonhalting4 := ⟨c5009M,
  GhostNGram.check_neverHalts c5009M c5009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5009t_closed)⟩
noncomputable def c5010M : Machine 4 := unpackMachine4 10251495497
noncomputable def c5010tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3c6719a83aab19c66a000380719a83aaa01c66a2aaa80719a8000119c4600003800369400000000600eaa8000180aaaa0000600003ce23694
noncomputable def c5010tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7500038d55554000e3540004e23281000038ce2740004e3389d3aab38cdf12aaace337c4aaaa000df10eaa8e337c4aaaa38cdf100000003281
noncomputable def c5010tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2932060133800) c5010tll c5010tlr
noncomputable def c5010trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15554671aa2000e00214d95550000aa2555401c6a880754671aa200000194e080004465382555438ce3540754e338d5555538ce3540750000aa2
noncomputable def c5010trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1557807144f555f19c513c076800040f555e000103c076c67140faaaa38a14f8eaace2853e3aaa00214faaaa800853e3aaa38a14faaaace2853e
noncomputable def c5010tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1021478198) c5010trl c5010trr
noncomputable def c5010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31421839573) c5010tl c5010tr
noncomputable def c5010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x138cc719c67100e3388c0018000), (unpackWindows 6 3 5 0x2aaa9d55555403a80038000), c5010t⟩
theorem c5010tll_closed : every (GhostNGram.checkLocal c5010M c5010S 2) c5010tll.values = true := by
  decide +kernel
theorem c5010tlr_closed : every (GhostNGram.checkLocal c5010M c5010S 2) c5010tlr.values = true := by
  decide +kernel
theorem c5010tl_closed : every (GhostNGram.checkLocal c5010M c5010S 2) c5010tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2932060133800) c5010tll c5010tlr (by decide +kernel) c5010tll_closed c5010tlr_closed
theorem c5010trl_closed : every (GhostNGram.checkLocal c5010M c5010S 2) c5010trl.values = true := by
  decide +kernel
theorem c5010trr_closed : every (GhostNGram.checkLocal c5010M c5010S 2) c5010trr.values = true := by
  decide +kernel
theorem c5010tr_closed : every (GhostNGram.checkLocal c5010M c5010S 2) c5010tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1021478198) c5010trl c5010trr (by decide +kernel) c5010trl_closed c5010trr_closed
theorem c5010t_closed : every (GhostNGram.checkLocal c5010M c5010S 2) c5010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31421839573) c5010tl c5010tr (by decide +kernel) c5010tl_closed c5010tr_closed
noncomputable def c5010 : VerifiedNonhalting4 := ⟨c5010M,
  GhostNGram.check_neverHalts c5010M c5010S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5010t_closed)⟩
noncomputable def c5011M : Machine 4 := unpackMachine4 10251511497
noncomputable def c5011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc0ef038ff20fcb3f2ffcb0fdc3c40fdf3f003030c0cfc03c7032
noncomputable def c5011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5011t⟩
theorem c5011t_closed : every (GhostNGram.checkLocal c5011M c5011S 1) c5011t.values = true := by
  decide +kernel
noncomputable def c5011 : VerifiedNonhalting4 := ⟨c5011M,
  GhostNGram.check_neverHalts c5011M c5011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5011t_closed)⟩
noncomputable def c5012M : Machine 4 := unpackMachine4 10318567497
noncomputable def c5012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003f03cc0e3fcbff2f03b0f10fcbcfc00c0cfc03c73f2
noncomputable def c5012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5012t⟩
theorem c5012t_closed : every (GhostNGram.checkLocal c5012M c5012S 1) c5012t.values = true := by
  decide +kernel
noncomputable def c5012 : VerifiedNonhalting4 := ⟨c5012M,
  GhostNGram.check_neverHalts c5012M c5012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5012t_closed)⟩
noncomputable def c5013M : Machine 4 := unpackMachine4 10382567497
noncomputable def c5013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cb03103c70f133f3cfc00c0c3cf0f0031
noncomputable def c5013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc0ec00fc033fcbff2f3c83f2cfc8c0e
noncomputable def c5013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c5013tl c5013tr
noncomputable def c5013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5013t⟩
theorem c5013tl_closed : every (GhostNGram.checkLocal c5013M c5013S 1) c5013tl.values = true := by
  decide +kernel
theorem c5013tr_closed : every (GhostNGram.checkLocal c5013M c5013S 1) c5013tr.values = true := by
  decide +kernel
theorem c5013t_closed : every (GhostNGram.checkLocal c5013M c5013S 1) c5013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c5013tl c5013tr (by decide +kernel) c5013tl_closed c5013tr_closed
noncomputable def c5013 : VerifiedNonhalting4 := ⟨c5013M,
  GhostNGram.check_neverHalts c5013M c5013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5013t_closed)⟩
noncomputable def c5014M : Machine 4 := unpackMachine4 10510567497
noncomputable def c5014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00fc0ff03bff23038003cfcb0f10fcbcfc00c0cfc03c4ff2
noncomputable def c5014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5014t⟩
theorem c5014t_closed : every (GhostNGram.checkLocal c5014M c5014S 1) c5014t.values = true := by
  decide +kernel
noncomputable def c5014 : VerifiedNonhalting4 := ⟨c5014M,
  GhostNGram.check_neverHalts c5014M c5014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5014t_closed)⟩
noncomputable def c5015M : Machine 4 := unpackMachine4 10324967497
noncomputable def c5015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c403c33f0ffcccc30f000c30300cc33f0
noncomputable def c5015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccf0f38c030fc8c0e3c38f03
noncomputable def c5015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c5015tl c5015tr
noncomputable def c5015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5015t⟩
theorem c5015tl_closed : every (GhostNGram.checkLocal c5015M c5015S 1) c5015tl.values = true := by
  decide +kernel
theorem c5015tr_closed : every (GhostNGram.checkLocal c5015M c5015S 1) c5015tr.values = true := by
  decide +kernel
theorem c5015t_closed : every (GhostNGram.checkLocal c5015M c5015S 1) c5015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c5015tl c5015tr (by decide +kernel) c5015tl_closed c5015tr_closed
noncomputable def c5015 : VerifiedNonhalting4 := ⟨c5015M,
  GhostNGram.check_neverHalts c5015M c5015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5015t_closed)⟩
noncomputable def c5016M : Machine 4 := unpackMachine4 10388967497
noncomputable def c5016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f300fc03303bcf20fcbc0e03c4cfcc0c4c3c00c003cf0f0cf2
noncomputable def c5016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5016t⟩
theorem c5016t_closed : every (GhostNGram.checkLocal c5016M c5016S 1) c5016t.values = true := by
  decide +kernel
noncomputable def c5016 : VerifiedNonhalting4 := ⟨c5016M,
  GhostNGram.check_neverHalts c5016M c5016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5016t_closed)⟩
noncomputable def c5017M : Machine 4 := unpackMachine4 10516967497
noncomputable def c5017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbcfc03c70f130f3c3c00c003cc0f0cfc
noncomputable def c5017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc00cc03f00fc0e3fcbff23038003
noncomputable def c5017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5017tl c5017tr
noncomputable def c5017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5017t⟩
theorem c5017tl_closed : every (GhostNGram.checkLocal c5017M c5017S 1) c5017tl.values = true := by
  decide +kernel
theorem c5017tr_closed : every (GhostNGram.checkLocal c5017M c5017S 1) c5017tr.values = true := by
  decide +kernel
theorem c5017t_closed : every (GhostNGram.checkLocal c5017M c5017S 1) c5017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5017tl c5017tr (by decide +kernel) c5017tl_closed c5017tr_closed
noncomputable def c5017 : VerifiedNonhalting4 := ⟨c5017M,
  GhostNGram.check_neverHalts c5017M c5017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5017t_closed)⟩
noncomputable def c5018M : Machine 4 := unpackMachine4 10644967497
noncomputable def c5018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc0e300c0f100c003c33f03f2
noncomputable def c5018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5018t⟩
theorem c5018t_closed : every (GhostNGram.checkLocal c5018M c5018S 1) c5018t.values = true := by
  decide +kernel
noncomputable def c5018 : VerifiedNonhalting4 := ⟨c5018M,
  GhostNGram.check_neverHalts c5018M c5018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5018t_closed)⟩
noncomputable def c5019M : Machine 4 := unpackMachine4 10772967497
noncomputable def c5019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0038c0e300c0f100c003c33f03f2
noncomputable def c5019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5019t⟩
theorem c5019t_closed : every (GhostNGram.checkLocal c5019M c5019S 1) c5019t.values = true := by
  decide +kernel
noncomputable def c5019 : VerifiedNonhalting4 := ⟨c5019M,
  GhostNGram.check_neverHalts c5019M c5019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5019t_closed)⟩
noncomputable def c5020M : Machine 4 := unpackMachine4 11156967497
noncomputable def c5020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0f303bc0e30cccfc03c4c3c00c003cf0f03f2
noncomputable def c5020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5020t⟩
theorem c5020t_closed : every (GhostNGram.checkLocal c5020M c5020S 1) c5020t.values = true := by
  decide +kernel
noncomputable def c5020 : VerifiedNonhalting4 := ⟨c5020M,
  GhostNGram.check_neverHalts c5020M c5020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5020t_closed)⟩
noncomputable def c5021M : Machine 4 := unpackMachine4 11284967497
noncomputable def c5021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c00e3038c3333f00f100c003c03f03f2
noncomputable def c5021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5021t⟩
theorem c5021t_closed : every (GhostNGram.checkLocal c5021M c5021S 1) c5021t.values = true := by
  decide +kernel
noncomputable def c5021 : VerifiedNonhalting4 := ⟨c5021M,
  GhostNGram.check_neverHalts c5021M c5021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5021t_closed)⟩
noncomputable def c5022M : Machine 4 := unpackMachine4 11412967497
noncomputable def c5022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03ff0f0338c333ccc0f10fc803c00c033033f0c0e
noncomputable def c5022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5022t⟩
theorem c5022t_closed : every (GhostNGram.checkLocal c5022M c5022S 1) c5022t.values = true := by
  decide +kernel
noncomputable def c5022 : VerifiedNonhalting4 := ⟨c5022M,
  GhostNGram.check_neverHalts c5022M c5022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5022t_closed)⟩
noncomputable def c5023M : Machine 4 := unpackMachine4 10264175497
noncomputable def c5023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0fc8c0e03c403033f000d
noncomputable def c5023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5023t⟩
theorem c5023t_closed : every (GhostNGram.checkLocal c5023M c5023S 1) c5023t.values = true := by
  decide +kernel
noncomputable def c5023 : VerifiedNonhalting4 := ⟨c5023M,
  GhostNGram.check_neverHalts c5023M c5023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5023t_closed)⟩
noncomputable def c5024M : Machine 4 := unpackMachine4 10264215497
noncomputable def c5024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0fc8c0e03c403033f000d
noncomputable def c5024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5024t⟩
theorem c5024t_closed : every (GhostNGram.checkLocal c5024M c5024S 1) c5024t.values = true := by
  decide +kernel
noncomputable def c5024 : VerifiedNonhalting4 := ⟨c5024M,
  GhostNGram.check_neverHalts c5024M c5024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5024t_closed)⟩
noncomputable def c5025M : Machine 4 := unpackMachine4 10264231497
noncomputable def c5025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334ffc03c400d33c0ff000c0c303cc0cfc
noncomputable def c5025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33cc0e00c83320fc8f0e
noncomputable def c5025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c5025tl c5025tr
noncomputable def c5025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5025t⟩
theorem c5025tl_closed : every (GhostNGram.checkLocal c5025M c5025S 1) c5025tl.values = true := by
  decide +kernel
theorem c5025tr_closed : every (GhostNGram.checkLocal c5025M c5025S 1) c5025tr.values = true := by
  decide +kernel
theorem c5025t_closed : every (GhostNGram.checkLocal c5025M c5025S 1) c5025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c5025tl c5025tr (by decide +kernel) c5025tl_closed c5025tr_closed
noncomputable def c5025 : VerifiedNonhalting4 := ⟨c5025M,
  GhostNGram.check_neverHalts c5025M c5025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5025t_closed)⟩
noncomputable def c5026M : Machine 4 := unpackMachine4 10264271497
noncomputable def c5026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f303bc0ef0cbcfd30c83f2f0f403d30f4cfc00c3c3003c4cfd
noncomputable def c5026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5026t⟩
theorem c5026t_closed : every (GhostNGram.checkLocal c5026M c5026S 1) c5026t.values = true := by
  decide +kernel
noncomputable def c5026 : VerifiedNonhalting4 := ⟨c5026M,
  GhostNGram.check_neverHalts c5026M c5026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5026t_closed)⟩
noncomputable def c5027M : Machine 4 := unpackMachine4 10264295497
noncomputable def c5027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03cc0e3c3bf0f00f40f10fc4cfc00c00f03ff03f2
noncomputable def c5027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5027t⟩
theorem c5027t_closed : every (GhostNGram.checkLocal c5027M c5027S 1) c5027t.values = true := by
  decide +kernel
noncomputable def c5027 : VerifiedNonhalting4 := ⟨c5027M,
  GhostNGram.check_neverHalts c5027M c5027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5027t_closed)⟩
noncomputable def c5028M : Machine 4 := unpackMachine4 10264303497
noncomputable def c5028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0fc8c0e03c403033f003d
noncomputable def c5028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5028t⟩
theorem c5028t_closed : every (GhostNGram.checkLocal c5028M c5028S 1) c5028t.values = true := by
  decide +kernel
noncomputable def c5028 : VerifiedNonhalting4 := ⟨c5028M,
  GhostNGram.check_neverHalts c5028M c5028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5028t_closed)⟩
noncomputable def c5029M : Machine 4 := unpackMachine4 10267391497
noncomputable def c5029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c3f20038c0e03c40cd00c0c3033f0032
noncomputable def c5029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5029t⟩
theorem c5029t_closed : every (GhostNGram.checkLocal c5029M c5029S 1) c5029t.values = true := by
  decide +kernel
noncomputable def c5029 : VerifiedNonhalting4 := ⟨c5029M,
  GhostNGram.check_neverHalts c5029M c5029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5029t_closed)⟩
noncomputable def c5030M : Machine 4 := unpackMachine4 10267399497
noncomputable def c5030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff03c3f20038c0e03c40cd00c0c3033f0032
noncomputable def c5030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5030t⟩
theorem c5030t_closed : every (GhostNGram.checkLocal c5030M c5030S 1) c5030t.values = true := by
  decide +kernel
noncomputable def c5030 : VerifiedNonhalting4 := ⟨c5030M,
  GhostNGram.check_neverHalts c5030M c5030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5030t_closed)⟩
noncomputable def c5031M : Machine 4 := unpackMachine4 10267415497
noncomputable def c5031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ffc3c00e00c83f23038cfc03c433000c0c303cc00cd
noncomputable def c5031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5031t⟩
theorem c5031t_closed : every (GhostNGram.checkLocal c5031M c5031S 1) c5031t.values = true := by
  decide +kernel
noncomputable def c5031 : VerifiedNonhalting4 := ⟨c5031M,
  GhostNGram.check_neverHalts c5031M c5031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5031t_closed)⟩
noncomputable def c5032M : Machine 4 := unpackMachine4 10267431497
noncomputable def c5032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34ffc03c40cd33c0ff000c0c303cc0cfc
noncomputable def c5032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33cc0e0cc83f20038f0e
noncomputable def c5032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5032tl c5032tr
noncomputable def c5032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5032t⟩
theorem c5032tl_closed : every (GhostNGram.checkLocal c5032M c5032S 1) c5032tl.values = true := by
  decide +kernel
theorem c5032tr_closed : every (GhostNGram.checkLocal c5032M c5032S 1) c5032tr.values = true := by
  decide +kernel
theorem c5032t_closed : every (GhostNGram.checkLocal c5032M c5032S 1) c5032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5032tl c5032tr (by decide +kernel) c5032tl_closed c5032tr_closed
noncomputable def c5032 : VerifiedNonhalting4 := ⟨c5032M,
  GhostNGram.check_neverHalts c5032M c5032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5032t_closed)⟩
noncomputable def c5033M : Machine 4 := unpackMachine4 10267463497
noncomputable def c5033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f4f3d03c7cf1ffc4ffcf0c4f3000c0c3033f3f31
noncomputable def c5033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcf3f3bc0ffc3c30e3c3800e00c83f23038cce
noncomputable def c5033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c5033tl c5033tr
noncomputable def c5033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5033t⟩
theorem c5033tl_closed : every (GhostNGram.checkLocal c5033M c5033S 1) c5033tl.values = true := by
  decide +kernel
theorem c5033tr_closed : every (GhostNGram.checkLocal c5033M c5033S 1) c5033tr.values = true := by
  decide +kernel
theorem c5033t_closed : every (GhostNGram.checkLocal c5033M c5033S 1) c5033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c5033tl c5033tr (by decide +kernel) c5033tl_closed c5033tr_closed
noncomputable def c5033 : VerifiedNonhalting4 := ⟨c5033M,
  GhostNGram.check_neverHalts c5033M c5033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5033t_closed)⟩
noncomputable def c5034M : Machine 4 := unpackMachine4 10267471497
noncomputable def c5034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c3f20038c0e03c40fd00c0c3033f0032
noncomputable def c5034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5034t⟩
theorem c5034t_closed : every (GhostNGram.checkLocal c5034M c5034S 1) c5034t.values = true := by
  decide +kernel
noncomputable def c5034 : VerifiedNonhalting4 := ⟨c5034M,
  GhostNGram.check_neverHalts c5034M c5034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5034t_closed)⟩
noncomputable def c5035M : Machine 4 := unpackMachine4 10267479497
noncomputable def c5035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c3f20038c0e03c40fd00c0c3033f0032
noncomputable def c5035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5035t⟩
theorem c5035t_closed : every (GhostNGram.checkLocal c5035M c5035S 1) c5035t.values = true := by
  decide +kernel
noncomputable def c5035 : VerifiedNonhalting4 := ⟨c5035M,
  GhostNGram.check_neverHalts c5035M c5035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5035t_closed)⟩
noncomputable def c5036M : Machine 4 := unpackMachine4 10267495497
noncomputable def c5036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3ff00f10fc43f000c0c303cc0cfc
noncomputable def c5036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33cf0e0fc800e303bc0f
noncomputable def c5036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5036tl c5036tr
noncomputable def c5036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5036t⟩
theorem c5036tl_closed : every (GhostNGram.checkLocal c5036M c5036S 1) c5036tl.values = true := by
  decide +kernel
theorem c5036tr_closed : every (GhostNGram.checkLocal c5036M c5036S 1) c5036tr.values = true := by
  decide +kernel
theorem c5036t_closed : every (GhostNGram.checkLocal c5036M c5036S 1) c5036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5036tl c5036tr (by decide +kernel) c5036tl_closed c5036tr_closed
noncomputable def c5036 : VerifiedNonhalting4 := ⟨c5036M,
  GhostNGram.check_neverHalts c5036M c5036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5036t_closed)⟩
noncomputable def c5037M : Machine 4 := unpackMachine4 10267503497
noncomputable def c5037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f10fc4cfc00c0c303cc0ffc
noncomputable def c5037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33cf0e0fc800e303bc0f
noncomputable def c5037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5037tl c5037tr
noncomputable def c5037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5037t⟩
theorem c5037tl_closed : every (GhostNGram.checkLocal c5037M c5037S 1) c5037tl.values = true := by
  decide +kernel
theorem c5037tr_closed : every (GhostNGram.checkLocal c5037M c5037S 1) c5037tr.values = true := by
  decide +kernel
theorem c5037t_closed : every (GhostNGram.checkLocal c5037M c5037S 1) c5037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5037tl c5037tr (by decide +kernel) c5037tl_closed c5037tr_closed
noncomputable def c5037 : VerifiedNonhalting4 := ⟨c5037M,
  GhostNGram.check_neverHalts c5037M c5037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5037t_closed)⟩
noncomputable def c5038M : Machine 4 := unpackMachine4 10267511497
noncomputable def c5038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c3f20038c0e03c40fd00c0c3033f0032
noncomputable def c5038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5038t⟩
theorem c5038t_closed : every (GhostNGram.checkLocal c5038M c5038S 1) c5038t.values = true := by
  decide +kernel
noncomputable def c5038 : VerifiedNonhalting4 := ⟨c5038M,
  GhostNGram.check_neverHalts c5038M c5038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5038t_closed)⟩
noncomputable def c5039M : Machine 4 := unpackMachine4 10270599497
noncomputable def c5039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c3f2303800f03c40cd00c0c3033f0032
noncomputable def c5039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5039t⟩
theorem c5039t_closed : every (GhostNGram.checkLocal c5039M c5039S 1) c5039t.values = true := by
  decide +kernel
noncomputable def c5039 : VerifiedNonhalting4 := ⟨c5039M,
  GhostNGram.check_neverHalts c5039M c5039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5039t_closed)⟩
noncomputable def c5040M : Machine 4 := unpackMachine4 10270615497
noncomputable def c5040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ffc3cc0e00c83f2003ccfc03c433000c0c303cc00cd
noncomputable def c5040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5040t⟩
theorem c5040t_closed : every (GhostNGram.checkLocal c5040M c5040S 1) c5040t.values = true := by
  decide +kernel
noncomputable def c5040 : VerifiedNonhalting4 := ⟨c5040M,
  GhostNGram.check_neverHalts c5040M c5040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5040t_closed)⟩
noncomputable def c5041M : Machine 4 := unpackMachine4 10270631497
noncomputable def c5041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34ffc03c40cd33c0ff000c0c303cc0cfc
noncomputable def c5041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33cf0e0cc83f2303800f
noncomputable def c5041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5041tl c5041tr
noncomputable def c5041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5041t⟩
theorem c5041tl_closed : every (GhostNGram.checkLocal c5041M c5041S 1) c5041tl.values = true := by
  decide +kernel
theorem c5041tr_closed : every (GhostNGram.checkLocal c5041M c5041S 1) c5041tr.values = true := by
  decide +kernel
theorem c5041t_closed : every (GhostNGram.checkLocal c5041M c5041S 1) c5041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5041tl c5041tr (by decide +kernel) c5041tl_closed c5041tr_closed
noncomputable def c5041 : VerifiedNonhalting4 := ⟨c5041M,
  GhostNGram.check_neverHalts c5041M c5041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5041t_closed)⟩
noncomputable def c5042M : Machine 4 := unpackMachine4 10270663497
noncomputable def c5042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f4f3d03c7cf1ffc4ffcf0c4f3000c0c3033f3f31
noncomputable def c5042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03c30ffc3ccce3f38c0e00c83f23c3800f
noncomputable def c5042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c5042tl c5042tr
noncomputable def c5042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5042t⟩
theorem c5042tl_closed : every (GhostNGram.checkLocal c5042M c5042S 1) c5042tl.values = true := by
  decide +kernel
theorem c5042tr_closed : every (GhostNGram.checkLocal c5042M c5042S 1) c5042tr.values = true := by
  decide +kernel
theorem c5042t_closed : every (GhostNGram.checkLocal c5042M c5042S 1) c5042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c5042tl c5042tr (by decide +kernel) c5042tl_closed c5042tr_closed
noncomputable def c5042 : VerifiedNonhalting4 := ⟨c5042M,
  GhostNGram.check_neverHalts c5042M c5042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5042t_closed)⟩
noncomputable def c5043M : Machine 4 := unpackMachine4 10270671497
noncomputable def c5043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c3f2303800f03c40fd00c0c3033f0032
noncomputable def c5043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5043t⟩
theorem c5043t_closed : every (GhostNGram.checkLocal c5043M c5043S 1) c5043t.values = true := by
  decide +kernel
noncomputable def c5043 : VerifiedNonhalting4 := ⟨c5043M,
  GhostNGram.check_neverHalts c5043M c5043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5043t_closed)⟩
noncomputable def c5044M : Machine 4 := unpackMachine4 10270695497
noncomputable def c5044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3ff00f10fc43f000c0c303cc0cfc
noncomputable def c5044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c00f0fc8c0e3c3bc0f
noncomputable def c5044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5044tl c5044tr
noncomputable def c5044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5044t⟩
theorem c5044tl_closed : every (GhostNGram.checkLocal c5044M c5044S 1) c5044tl.values = true := by
  decide +kernel
theorem c5044tr_closed : every (GhostNGram.checkLocal c5044M c5044S 1) c5044tr.values = true := by
  decide +kernel
theorem c5044t_closed : every (GhostNGram.checkLocal c5044M c5044S 1) c5044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5044tl c5044tr (by decide +kernel) c5044tl_closed c5044tr_closed
noncomputable def c5044 : VerifiedNonhalting4 := ⟨c5044M,
  GhostNGram.check_neverHalts c5044M c5044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5044t_closed)⟩
noncomputable def c5045M : Machine 4 := unpackMachine4 10270703497
noncomputable def c5045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f10fc4cfc00c0c303cc0ffc
noncomputable def c5045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c00f0fc8c0e3c3bc0f
noncomputable def c5045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5045tl c5045tr
noncomputable def c5045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5045t⟩
theorem c5045tl_closed : every (GhostNGram.checkLocal c5045M c5045S 1) c5045tl.values = true := by
  decide +kernel
theorem c5045tr_closed : every (GhostNGram.checkLocal c5045M c5045S 1) c5045tr.values = true := by
  decide +kernel
theorem c5045t_closed : every (GhostNGram.checkLocal c5045M c5045S 1) c5045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5045tl c5045tr (by decide +kernel) c5045tl_closed c5045tr_closed
noncomputable def c5045 : VerifiedNonhalting4 := ⟨c5045M,
  GhostNGram.check_neverHalts c5045M c5045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5045t_closed)⟩
noncomputable def c5046M : Machine 4 := unpackMachine4 10270711497
noncomputable def c5046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c3f2303800f03c40fd00c0c3033f0032
noncomputable def c5046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5046t⟩
theorem c5046t_closed : every (GhostNGram.checkLocal c5046M c5046S 1) c5046t.values = true := by
  decide +kernel
noncomputable def c5046 : VerifiedNonhalting4 := ⟨c5046M,
  GhostNGram.check_neverHalts c5046M c5046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5046t_closed)⟩
noncomputable def c5047M : Machine 4 := unpackMachine4 10276991497
noncomputable def c5047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f103370cd33f3cfc00c0c30f0c00f1
noncomputable def c5047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc0f8c3ef0fbff20fcb3f23fc803e
noncomputable def c5047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5047tl c5047tr
noncomputable def c5047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5047t⟩
theorem c5047tl_closed : every (GhostNGram.checkLocal c5047M c5047S 1) c5047tl.values = true := by
  decide +kernel
theorem c5047tr_closed : every (GhostNGram.checkLocal c5047M c5047S 1) c5047tr.values = true := by
  decide +kernel
theorem c5047t_closed : every (GhostNGram.checkLocal c5047M c5047S 1) c5047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5047tl c5047tr (by decide +kernel) c5047tl_closed c5047tr_closed
noncomputable def c5047 : VerifiedNonhalting4 := ⟨c5047M,
  GhostNGram.check_neverHalts c5047M c5047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5047t_closed)⟩
noncomputable def c5048M : Machine 4 := unpackMachine4 10276999497
noncomputable def c5048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c3f230fb00f03c4ccd00c3c3033f0c32
noncomputable def c5048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5048t⟩
theorem c5048t_closed : every (GhostNGram.checkLocal c5048M c5048S 1) c5048t.values = true := by
  decide +kernel
noncomputable def c5048 : VerifiedNonhalting4 := ⟨c5048M,
  GhostNGram.check_neverHalts c5048M c5048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5048t_closed)⟩
noncomputable def c5049M : Machine 4 := unpackMachine4 10277031497
noncomputable def c5049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334cfc3ff00f1f3c0ff000c3c3033c3ff0
noncomputable def c5049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3cfbc0ff33cc3e3f343320fc833e
noncomputable def c5049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c5049tl c5049tr
noncomputable def c5049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5049t⟩
theorem c5049tl_closed : every (GhostNGram.checkLocal c5049M c5049S 1) c5049tl.values = true := by
  decide +kernel
theorem c5049tr_closed : every (GhostNGram.checkLocal c5049M c5049S 1) c5049tr.values = true := by
  decide +kernel
theorem c5049t_closed : every (GhostNGram.checkLocal c5049M c5049S 1) c5049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c5049tl c5049tr (by decide +kernel) c5049tl_closed c5049tr_closed
noncomputable def c5049 : VerifiedNonhalting4 := ⟨c5049M,
  GhostNGram.check_neverHalts c5049M c5049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5049t_closed)⟩
noncomputable def c5050M : Machine 4 := unpackMachine4 10277071497
noncomputable def c5050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c3f230fbc3e03c4cfd00c3c3033f3cfd
noncomputable def c5050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5050t⟩
theorem c5050t_closed : every (GhostNGram.checkLocal c5050M c5050S 1) c5050t.values = true := by
  decide +kernel
noncomputable def c5050 : VerifiedNonhalting4 := ⟨c5050M,
  GhostNGram.check_neverHalts c5050M c5050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5050t_closed)⟩
noncomputable def c5051M : Machine 4 := unpackMachine4 10277079497
noncomputable def c5051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c3f230f80f100c3c3033f0cfd
noncomputable def c5051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5051t⟩
theorem c5051t_closed : every (GhostNGram.checkLocal c5051M c5051S 1) c5051t.values = true := by
  decide +kernel
noncomputable def c5051 : VerifiedNonhalting4 := ⟨c5051M,
  GhostNGram.check_neverHalts c5051M c5051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5051t_closed)⟩
noncomputable def c5052M : Machine 4 := unpackMachine4 10277095497
noncomputable def c5052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f133f03fc3ff03f03fc0cf000c3c30f3c3ff0
noncomputable def c5052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccf30f833e0ff4ffd0fc8f3e
noncomputable def c5052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5052tl c5052tr
noncomputable def c5052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5052t⟩
theorem c5052tl_closed : every (GhostNGram.checkLocal c5052M c5052S 1) c5052tl.values = true := by
  decide +kernel
theorem c5052tr_closed : every (GhostNGram.checkLocal c5052M c5052S 1) c5052tr.values = true := by
  decide +kernel
theorem c5052t_closed : every (GhostNGram.checkLocal c5052M c5052S 1) c5052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5052tl c5052tr (by decide +kernel) c5052tl_closed c5052tr_closed
noncomputable def c5052 : VerifiedNonhalting4 := ⟨c5052M,
  GhostNGram.check_neverHalts c5052M c5052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5052t_closed)⟩
noncomputable def c5053M : Machine 4 := unpackMachine4 10277103497
noncomputable def c5053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4ffc03c7ff000c3c30f3c0cfc
noncomputable def c5053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33cc3e0ff4ffd0fc8f3e
noncomputable def c5053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5053tl c5053tr
noncomputable def c5053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5053t⟩
theorem c5053tl_closed : every (GhostNGram.checkLocal c5053M c5053S 1) c5053tl.values = true := by
  decide +kernel
theorem c5053tr_closed : every (GhostNGram.checkLocal c5053M c5053S 1) c5053tr.values = true := by
  decide +kernel
theorem c5053t_closed : every (GhostNGram.checkLocal c5053M c5053S 1) c5053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5053tl c5053tr (by decide +kernel) c5053tl_closed c5053tr_closed
noncomputable def c5053 : VerifiedNonhalting4 := ⟨c5053M,
  GhostNGram.check_neverHalts c5053M c5053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5053t_closed)⟩
noncomputable def c5054M : Machine 4 := unpackMachine4 10277111497
noncomputable def c5054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0fc8c3e0ff80f100c3c3033f0cfd
noncomputable def c5054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5054t⟩
theorem c5054t_closed : every (GhostNGram.checkLocal c5054M c5054S 1) c5054t.values = true := by
  decide +kernel
noncomputable def c5054 : VerifiedNonhalting4 := ⟨c5054M,
  GhostNGram.check_neverHalts c5054M c5054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5054t_closed)⟩
noncomputable def c5055M : Machine 4 := unpackMachine4 10280191497
noncomputable def c5055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdc3c4c0df034c31f0c4cfc00c0c30f3f00f1
noncomputable def c5055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc0f03fb0fe33f803e30f8ff20fcb3f2ffcbc3e
noncomputable def c5055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c5055tl c5055tr
noncomputable def c5055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5055t⟩
theorem c5055tl_closed : every (GhostNGram.checkLocal c5055M c5055S 1) c5055tl.values = true := by
  decide +kernel
theorem c5055tr_closed : every (GhostNGram.checkLocal c5055M c5055S 1) c5055tr.values = true := by
  decide +kernel
theorem c5055t_closed : every (GhostNGram.checkLocal c5055M c5055S 1) c5055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c5055tl c5055tr (by decide +kernel) c5055tl_closed c5055tr_closed
noncomputable def c5055 : VerifiedNonhalting4 := ⟨c5055M,
  GhostNGram.check_neverHalts c5055M c5055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5055t_closed)⟩
noncomputable def c5056M : Machine 4 := unpackMachine4 10280231497
noncomputable def c5056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0fc8c3e33f80f100c0cfcf0c7c0d
noncomputable def c5056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5056t⟩
theorem c5056t_closed : every (GhostNGram.checkLocal c5056M c5056S 1) c5056t.values = true := by
  decide +kernel
noncomputable def c5056 : VerifiedNonhalting4 := ⟨c5056M,
  GhostNGram.check_neverHalts c5056M c5056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5056t_closed)⟩
noncomputable def c5057M : Machine 4 := unpackMachine4 10280263497
noncomputable def c5057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef03cc3ef0f8cfe03c7c3d00c0cfcf0c43f2
noncomputable def c5057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5057t⟩
theorem c5057t_closed : every (GhostNGram.checkLocal c5057M c5057S 1) c5057t.values = true := by
  decide +kernel
noncomputable def c5057 : VerifiedNonhalting4 := ⟨c5057M,
  GhostNGram.check_neverHalts c5057M c5057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5057t_closed)⟩
noncomputable def c5058M : Machine 4 := unpackMachine4 10280271497
noncomputable def c5058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33fbcfe30fbc320fcbc3e33f40f1f0f4cfc00c3c30f0c7cfd
noncomputable def c5058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5058t⟩
theorem c5058t_closed : every (GhostNGram.checkLocal c5058M c5058S 1) c5058t.values = true := by
  decide +kernel
noncomputable def c5058 : VerifiedNonhalting4 := ⟨c5058M,
  GhostNGram.check_neverHalts c5058M c5058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5058t_closed)⟩
noncomputable def c5059M : Machine 4 := unpackMachine4 10280295497
noncomputable def c5059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0fc8c3e33f80f100c0cfcf0c7c3d
noncomputable def c5059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5059t⟩
theorem c5059t_closed : every (GhostNGram.checkLocal c5059M c5059S 1) c5059t.values = true := by
  decide +kernel
noncomputable def c5059 : VerifiedNonhalting4 := ⟨c5059M,
  GhostNGram.check_neverHalts c5059M c5059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5059t_closed)⟩
noncomputable def c5060M : Machine 4 := unpackMachine4 10280303497
noncomputable def c5060tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f43f1ffc7c3df0c40f100c0cfc3ff3cf1
noncomputable def c5060tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cffef03fccf30f8f3e3ff7ffd0fc8cfe
noncomputable def c5060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5060tl c5060tr
noncomputable def c5060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5060t⟩
theorem c5060tl_closed : every (GhostNGram.checkLocal c5060M c5060S 1) c5060tl.values = true := by
  decide +kernel
theorem c5060tr_closed : every (GhostNGram.checkLocal c5060M c5060S 1) c5060tr.values = true := by
  decide +kernel
theorem c5060t_closed : every (GhostNGram.checkLocal c5060M c5060S 1) c5060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5060tl c5060tr (by decide +kernel) c5060tl_closed c5060tr_closed
noncomputable def c5060 : VerifiedNonhalting4 := ⟨c5060M,
  GhostNGram.check_neverHalts c5060M c5060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5060t_closed)⟩
noncomputable def c5061M : Machine 4 := unpackMachine4 10280311497
noncomputable def c5061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0fc8c3e33f80f100c0cfcf0c7c3d
noncomputable def c5061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5061t⟩
theorem c5061t_closed : every (GhostNGram.checkLocal c5061M c5061S 1) c5061t.values = true := by
  decide +kernel
noncomputable def c5061 : VerifiedNonhalting4 := ⟨c5061M,
  GhostNGram.check_neverHalts c5061M c5061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5061t_closed)⟩
noncomputable def c5062M : Machine 4 := unpackMachine4 10283391497
noncomputable def c5062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4ccdf337cfc00c3c3033f00f1
noncomputable def c5062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc3ef0fbff20fcb3f23fcb03e
noncomputable def c5062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5062tl c5062tr
noncomputable def c5062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5062t⟩
theorem c5062tl_closed : every (GhostNGram.checkLocal c5062M c5062S 1) c5062tl.values = true := by
  decide +kernel
theorem c5062tr_closed : every (GhostNGram.checkLocal c5062M c5062S 1) c5062tr.values = true := by
  decide +kernel
theorem c5062t_closed : every (GhostNGram.checkLocal c5062M c5062S 1) c5062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5062tl c5062tr (by decide +kernel) c5062tl_closed c5062tr_closed
noncomputable def c5062 : VerifiedNonhalting4 := ⟨c5062M,
  GhostNGram.check_neverHalts c5062M c5062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5062t_closed)⟩
noncomputable def c5063M : Machine 4 := unpackMachine4 10283399497
noncomputable def c5063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300ff03cc3ef0c83f2f0f8ccdf334cfc00c3c3003c4c32
noncomputable def c5063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5063t⟩
theorem c5063t_closed : every (GhostNGram.checkLocal c5063M c5063S 1) c5063t.values = true := by
  decide +kernel
noncomputable def c5063 : VerifiedNonhalting4 := ⟨c5063M,
  GhostNGram.check_neverHalts c5063M c5063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5063t_closed)⟩
noncomputable def c5064M : Machine 4 := unpackMachine4 10283463497
noncomputable def c5064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33fbcfe30fbc320fcbc3e33f40f1f0f4cfc00c3c30f0c7cfd
noncomputable def c5064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5064t⟩
theorem c5064t_closed : every (GhostNGram.checkLocal c5064M c5064S 1) c5064t.values = true := by
  decide +kernel
noncomputable def c5064 : VerifiedNonhalting4 := ⟨c5064M,
  GhostNGram.check_neverHalts c5064M c5064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5064t_closed)⟩
noncomputable def c5065M : Machine 4 := unpackMachine4 10283471497
noncomputable def c5065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef03fc320fc8c3e03c4cfd00c3c3033f3cfd
noncomputable def c5065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5065t⟩
theorem c5065t_closed : every (GhostNGram.checkLocal c5065M c5065S 1) c5065t.values = true := by
  decide +kernel
noncomputable def c5065 : VerifiedNonhalting4 := ⟨c5065M,
  GhostNGram.check_neverHalts c5065M c5065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5065t_closed)⟩
noncomputable def c5066M : Machine 4 := unpackMachine4 10283479497
noncomputable def c5066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef03fc320fc8c3e03c4cfd00c3c3033f3cfd
noncomputable def c5066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5066t⟩
theorem c5066t_closed : every (GhostNGram.checkLocal c5066M c5066S 1) c5066t.values = true := by
  decide +kernel
noncomputable def c5066 : VerifiedNonhalting4 := ⟨c5066M,
  GhostNGram.check_neverHalts c5066M c5066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5066t_closed)⟩
noncomputable def c5067M : Machine 4 := unpackMachine4 10283511497
noncomputable def c5067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cffefffbcfef0f8cfe0ff83f2f3f7c3203c4030f0c0cfc33f4c3e
noncomputable def c5067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5067t⟩
theorem c5067t_closed : every (GhostNGram.checkLocal c5067M c5067S 1) c5067t.values = true := by
  decide +kernel
noncomputable def c5067 : VerifiedNonhalting4 := ⟨c5067M,
  GhostNGram.check_neverHalts c5067M c5067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5067t_closed)⟩
noncomputable def c5068M : Machine 4 := unpackMachine4 10283519497
noncomputable def c5068tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f23cfcbf032fc3f4f03200fcbf0fc003c430fc000c3f0303c3f0f0fd
noncomputable def c5068tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3ff3cf3c03ff00f0cf3c3f3e3fcfbf03e0c0f8f03e03cfbff3e
noncomputable def c5068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c5068tl c5068tr
noncomputable def c5068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c5068t⟩
theorem c5068tl_closed : every (GhostNGram.checkLocal c5068M c5068S 2) c5068tl.values = true := by
  decide +kernel
theorem c5068tr_closed : every (GhostNGram.checkLocal c5068M c5068S 2) c5068tr.values = true := by
  decide +kernel
theorem c5068t_closed : every (GhostNGram.checkLocal c5068M c5068S 2) c5068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c5068tl c5068tr (by decide +kernel) c5068tl_closed c5068tr_closed
noncomputable def c5068 : VerifiedNonhalting4 := ⟨c5068M,
  GhostNGram.check_neverHalts c5068M c5068S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5068t_closed)⟩
noncomputable def c5069M : Machine 4 := unpackMachine4 10414567497
noncomputable def c5069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc0f0fc8c3ef0f80f133c8cfc00c3c3cc0c7cf2
noncomputable def c5069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5069t⟩
theorem c5069t_closed : every (GhostNGram.checkLocal c5069M c5069S 1) c5069t.values = true := by
  decide +kernel
noncomputable def c5069 : VerifiedNonhalting4 := ⟨c5069M,
  GhostNGram.check_neverHalts c5069M c5069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5069t_closed)⟩
noncomputable def c5070M : Machine 4 := unpackMachine4 10542567497
noncomputable def c5070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc00fc03f0fbff230f8003cfcb0f10fcbcfc00c0cfc03c4ff2
noncomputable def c5070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5070t⟩
theorem c5070t_closed : every (GhostNGram.checkLocal c5070M c5070S 1) c5070t.values = true := by
  decide +kernel
noncomputable def c5070 : VerifiedNonhalting4 := ⟨c5070M,
  GhostNGram.check_neverHalts c5070M c5070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5070t_closed)⟩
noncomputable def c5071M : Machine 4 := unpackMachine4 11054567497
noncomputable def c5071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f03fc3e33fbcfe03c43f200c0cfcf0c4c3e
noncomputable def c5071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5071t⟩
theorem c5071t_closed : every (GhostNGram.checkLocal c5071M c5071S 1) c5071t.values = true := by
  decide +kernel
noncomputable def c5071 : VerifiedNonhalting4 := ⟨c5071M,
  GhostNGram.check_neverHalts c5071M c5071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5071t_closed)⟩
noncomputable def c5072M : Machine 4 := unpackMachine4 10292967497
noncomputable def c5072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f10fc4cfc00c00f003f0ffc
noncomputable def c5072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f30f8f3e303cf0f
noncomputable def c5072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c5072tl c5072tr
noncomputable def c5072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5072t⟩
theorem c5072tl_closed : every (GhostNGram.checkLocal c5072M c5072S 1) c5072tl.values = true := by
  decide +kernel
theorem c5072tr_closed : every (GhostNGram.checkLocal c5072M c5072S 1) c5072tr.values = true := by
  decide +kernel
theorem c5072t_closed : every (GhostNGram.checkLocal c5072M c5072S 1) c5072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c5072tl c5072tr (by decide +kernel) c5072tl_closed c5072tr_closed
noncomputable def c5072 : VerifiedNonhalting4 := ⟨c5072M,
  GhostNGram.check_neverHalts c5072M c5072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5072t_closed)⟩
noncomputable def c5073M : Machine 4 := unpackMachine4 10296191497
noncomputable def c5073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c03e30f80cd00c0cfc03c43f2
noncomputable def c5073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5073t⟩
theorem c5073t_closed : every (GhostNGram.checkLocal c5073M c5073S 1) c5073t.values = true := by
  decide +kernel
noncomputable def c5073 : VerifiedNonhalting4 := ⟨c5073M,
  GhostNGram.check_neverHalts c5073M c5073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5073t_closed)⟩
noncomputable def c5074M : Machine 4 := unpackMachine4 10296199497
noncomputable def c5074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c3f230f800f03c40cd00c0c3033f0032
noncomputable def c5074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5074t⟩
theorem c5074t_closed : every (GhostNGram.checkLocal c5074M c5074S 1) c5074t.values = true := by
  decide +kernel
noncomputable def c5074 : VerifiedNonhalting4 := ⟨c5074M,
  GhostNGram.check_neverHalts c5074M c5074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5074t_closed)⟩
noncomputable def c5075M : Machine 4 := unpackMachine4 10296215497
noncomputable def c5075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0fc8c3ef03c0f100c033033f00cd
noncomputable def c5075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5075t⟩
theorem c5075t_closed : every (GhostNGram.checkLocal c5075M c5075S 1) c5075t.values = true := by
  decide +kernel
noncomputable def c5075 : VerifiedNonhalting4 := ⟨c5075M,
  GhostNGram.check_neverHalts c5075M c5075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5075t_closed)⟩
noncomputable def c5076M : Machine 4 := unpackMachine4 10296231497
noncomputable def c5076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33cf3e0fc8c3ef03c3cd03c40cd33f003033c0ff03ff0332
noncomputable def c5076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5076t⟩
theorem c5076t_closed : every (GhostNGram.checkLocal c5076M c5076S 1) c5076t.values = true := by
  decide +kernel
noncomputable def c5076 : VerifiedNonhalting4 := ⟨c5076M,
  GhostNGram.check_neverHalts c5076M c5076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5076t_closed)⟩
noncomputable def c5077M : Machine 4 := unpackMachine4 10296263497
noncomputable def c5077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0f40fd33f40f100c0cfcf0c4c3d
noncomputable def c5077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfef3f8c3e3ff7ffd0fcbc3e
noncomputable def c5077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5077tl c5077tr
noncomputable def c5077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5077t⟩
theorem c5077tl_closed : every (GhostNGram.checkLocal c5077M c5077S 1) c5077tl.values = true := by
  decide +kernel
theorem c5077tr_closed : every (GhostNGram.checkLocal c5077M c5077S 1) c5077tr.values = true := by
  decide +kernel
theorem c5077t_closed : every (GhostNGram.checkLocal c5077M c5077S 1) c5077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5077tl c5077tr (by decide +kernel) c5077tl_closed c5077tr_closed
noncomputable def c5077 : VerifiedNonhalting4 := ⟨c5077M,
  GhostNGram.check_neverHalts c5077M c5077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5077t_closed)⟩
noncomputable def c5078M : Machine 4 := unpackMachine4 10296271497
noncomputable def c5078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0fc8c3e03c403033f00fd
noncomputable def c5078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5078t⟩
theorem c5078t_closed : every (GhostNGram.checkLocal c5078M c5078S 1) c5078t.values = true := by
  decide +kernel
noncomputable def c5078 : VerifiedNonhalting4 := ⟨c5078M,
  GhostNGram.check_neverHalts c5078M c5078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5078t_closed)⟩
noncomputable def c5079M : Machine 4 := unpackMachine4 10296279497
noncomputable def c5079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00f8c3e303c0fd00c0cfc03c43f2
noncomputable def c5079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5079t⟩
theorem c5079t_closed : every (GhostNGram.checkLocal c5079M c5079S 1) c5079t.values = true := by
  decide +kernel
noncomputable def c5079 : VerifiedNonhalting4 := ⟨c5079M,
  GhostNGram.check_neverHalts c5079M c5079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5079t_closed)⟩
noncomputable def c5080M : Machine 4 := unpackMachine4 10296295497
noncomputable def c5080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03cc3e3cfbf0f03f40f10fc4cfc00c03f03ff03f2
noncomputable def c5080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5080t⟩
theorem c5080t_closed : every (GhostNGram.checkLocal c5080M c5080S 1) c5080t.values = true := by
  decide +kernel
noncomputable def c5080 : VerifiedNonhalting4 := ⟨c5080M,
  GhostNGram.check_neverHalts c5080M c5080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5080t_closed)⟩
noncomputable def c5081M : Machine 4 := unpackMachine4 10296303497
noncomputable def c5081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f30f8f3efc3c3f103f4ffc00c0cfc03c43f2
noncomputable def c5081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5081t⟩
theorem c5081t_closed : every (GhostNGram.checkLocal c5081M c5081S 1) c5081t.values = true := by
  decide +kernel
noncomputable def c5081 : VerifiedNonhalting4 := ⟨c5081M,
  GhostNGram.check_neverHalts c5081M c5081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5081t_closed)⟩
noncomputable def c5082M : Machine 4 := unpackMachine4 10296311497
noncomputable def c5082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0fc8c3e03c403033f00fd
noncomputable def c5082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5082t⟩
theorem c5082t_closed : every (GhostNGram.checkLocal c5082M c5082S 1) c5082t.values = true := by
  decide +kernel
noncomputable def c5082 : VerifiedNonhalting4 := ⟨c5082M,
  GhostNGram.check_neverHalts c5082M c5082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5082t_closed)⟩
noncomputable def c5083M : Machine 4 := unpackMachine4 10299367497
noncomputable def c5083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f30f80fe03c403033f03f2
noncomputable def c5083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5083t⟩
theorem c5083t_closed : every (GhostNGram.checkLocal c5083M c5083S 1) c5083t.values = true := by
  decide +kernel
noncomputable def c5083 : VerifiedNonhalting4 := ⟨c5083M,
  GhostNGram.check_neverHalts c5083M c5083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5083t_closed)⟩
noncomputable def c5084M : Machine 4 := unpackMachine4 10302599497
noncomputable def c5084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3f230fbc0f03c43cd00c0cf033f0332
noncomputable def c5084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5084t⟩
theorem c5084t_closed : every (GhostNGram.checkLocal c5084M c5084S 1) c5084t.values = true := by
  decide +kernel
noncomputable def c5084 : VerifiedNonhalting4 := ⟨c5084M,
  GhostNGram.check_neverHalts c5084M c5084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5084t_closed)⟩
noncomputable def c5085M : Machine 4 := unpackMachine4 10302615497
noncomputable def c5085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ffc03c4ff000c033033c0cfc
noncomputable def c5085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c0cff33fc0f0fc8c3e3cfbf0f
noncomputable def c5085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5085tl c5085tr
noncomputable def c5085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5085t⟩
theorem c5085tl_closed : every (GhostNGram.checkLocal c5085M c5085S 1) c5085tl.values = true := by
  decide +kernel
theorem c5085tr_closed : every (GhostNGram.checkLocal c5085M c5085S 1) c5085tr.values = true := by
  decide +kernel
theorem c5085t_closed : every (GhostNGram.checkLocal c5085M c5085S 1) c5085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5085tl c5085tr (by decide +kernel) c5085tl_closed c5085tr_closed
noncomputable def c5085 : VerifiedNonhalting4 := ⟨c5085M,
  GhostNGram.check_neverHalts c5085M c5085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5085t_closed)⟩
noncomputable def c5086M : Machine 4 := unpackMachine4 10302631497
noncomputable def c5086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c0cff33fc0f30f8f3efc3c33203c43cd33f003033c0ff03ff03f2
noncomputable def c5086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5086t⟩
theorem c5086t_closed : every (GhostNGram.checkLocal c5086M c5086S 1) c5086t.values = true := by
  decide +kernel
noncomputable def c5086 : VerifiedNonhalting4 := ⟨c5086M,
  GhostNGram.check_neverHalts c5086M c5086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5086t_closed)⟩
noncomputable def c5087M : Machine 4 := unpackMachine4 10302655497
noncomputable def c5087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3f230fbc0f03c43fd00c0cf033f0332
noncomputable def c5087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5087t⟩
theorem c5087t_closed : every (GhostNGram.checkLocal c5087M c5087S 1) c5087t.values = true := by
  decide +kernel
noncomputable def c5087 : VerifiedNonhalting4 := ⟨c5087M,
  GhostNGram.check_neverHalts c5087M c5087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5087t_closed)⟩
noncomputable def c5088M : Machine 4 := unpackMachine4 10302671497
noncomputable def c5088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c43fd0cc8cfc00c0cf03fc0ffc
noncomputable def c5088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf033fccf0f3fc0f3cf8cfe3ffbf0f
noncomputable def c5088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c5088tl c5088tr
noncomputable def c5088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5088t⟩
theorem c5088tl_closed : every (GhostNGram.checkLocal c5088M c5088S 1) c5088tl.values = true := by
  decide +kernel
theorem c5088tr_closed : every (GhostNGram.checkLocal c5088M c5088S 1) c5088tr.values = true := by
  decide +kernel
theorem c5088t_closed : every (GhostNGram.checkLocal c5088M c5088S 1) c5088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c5088tl c5088tr (by decide +kernel) c5088tl_closed c5088tr_closed
noncomputable def c5088 : VerifiedNonhalting4 := ⟨c5088M,
  GhostNGram.check_neverHalts c5088M c5088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5088t_closed)⟩
noncomputable def c5089M : Machine 4 := unpackMachine4 10302695497
noncomputable def c5089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3ff00f10fc4ff000c0cf00fc0cfc
noncomputable def c5089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c0cff33fc0f0fc8c3e3cfbf0f
noncomputable def c5089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5089tl c5089tr
noncomputable def c5089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5089t⟩
theorem c5089tl_closed : every (GhostNGram.checkLocal c5089M c5089S 1) c5089tl.values = true := by
  decide +kernel
theorem c5089tr_closed : every (GhostNGram.checkLocal c5089M c5089S 1) c5089tr.values = true := by
  decide +kernel
theorem c5089t_closed : every (GhostNGram.checkLocal c5089M c5089S 1) c5089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5089tl c5089tr (by decide +kernel) c5089tl_closed c5089tr_closed
noncomputable def c5089 : VerifiedNonhalting4 := ⟨c5089M,
  GhostNGram.check_neverHalts c5089M c5089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5089t_closed)⟩
noncomputable def c5090M : Machine 4 := unpackMachine4 10302703497
noncomputable def c5090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40f10fc4cfc00c0cf03fc0ffc
noncomputable def c5090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c0cff33fc0f0fc8c3e3cfbf0f
noncomputable def c5090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5090tl c5090tr
noncomputable def c5090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5090t⟩
theorem c5090tl_closed : every (GhostNGram.checkLocal c5090M c5090S 1) c5090tl.values = true := by
  decide +kernel
theorem c5090tr_closed : every (GhostNGram.checkLocal c5090M c5090S 1) c5090tr.values = true := by
  decide +kernel
theorem c5090t_closed : every (GhostNGram.checkLocal c5090M c5090S 1) c5090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5090tl c5090tr (by decide +kernel) c5090tl_closed c5090tr_closed
noncomputable def c5090 : VerifiedNonhalting4 := ⟨c5090M,
  GhostNGram.check_neverHalts c5090M c5090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5090t_closed)⟩
noncomputable def c5091M : Machine 4 := unpackMachine4 10302711497
noncomputable def c5091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c0cff33fc0f30f8f3efc3c33203c43fd33f003033c0ff03ff03f2
noncomputable def c5091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5091t⟩
theorem c5091t_closed : every (GhostNGram.checkLocal c5091M c5091S 1) c5091t.values = true := by
  decide +kernel
noncomputable def c5091 : VerifiedNonhalting4 := ⟨c5091M,
  GhostNGram.check_neverHalts c5091M c5091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5091t_closed)⟩
noncomputable def c5092M : Machine 4 := unpackMachine4 11585767497
noncomputable def c5092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c3f200c0cfc03c4003
noncomputable def c5092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5092t⟩
theorem c5092t_closed : every (GhostNGram.checkLocal c5092M c5092S 1) c5092t.values = true := by
  decide +kernel
noncomputable def c5092 : VerifiedNonhalting4 := ⟨c5092M,
  GhostNGram.check_neverHalts c5092M c5092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5092t_closed)⟩
noncomputable def c5093M : Machine 4 := unpackMachine4 11649767497
noncomputable def c5093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303c003f3c83f2f00c0f2c0c40f133f003030f3c3c00c4cf2
noncomputable def c5093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5093t⟩
theorem c5093t_closed : every (GhostNGram.checkLocal c5093M c5093S 1) c5093t.values = true := by
  decide +kernel
noncomputable def c5093 : VerifiedNonhalting4 := ⟨c5093M,
  GhostNGram.check_neverHalts c5093M c5093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5093t_closed)⟩
noncomputable def c5094M : Machine 4 := unpackMachine4 11713775497
noncomputable def c5094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb0f103370cd33f3cfc00c0c3000f00f1
noncomputable def c5094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fc03003f00f000f003cfc8ff2ffc8c03
noncomputable def c5094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5094tl c5094tr
noncomputable def c5094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5094t⟩
theorem c5094tl_closed : every (GhostNGram.checkLocal c5094M c5094S 1) c5094tl.values = true := by
  decide +kernel
theorem c5094tr_closed : every (GhostNGram.checkLocal c5094M c5094S 1) c5094tr.values = true := by
  decide +kernel
theorem c5094t_closed : every (GhostNGram.checkLocal c5094M c5094S 1) c5094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5094tl c5094tr (by decide +kernel) c5094tl_closed c5094tr_closed
noncomputable def c5094 : VerifiedNonhalting4 := ⟨c5094M,
  GhostNGram.check_neverHalts c5094M c5094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5094t_closed)⟩
noncomputable def c5095M : Machine 4 := unpackMachine4 11713783497
noncomputable def c5095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c80cdc3c400dc337cfc00c4c3c00c0c3033f00f1
noncomputable def c5095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c00f300fc03c03fff2000f3f2c3c83f23fcb003
noncomputable def c5095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c5095tl c5095tr
noncomputable def c5095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5095t⟩
theorem c5095tl_closed : every (GhostNGram.checkLocal c5095M c5095S 1) c5095tl.values = true := by
  decide +kernel
theorem c5095tr_closed : every (GhostNGram.checkLocal c5095M c5095S 1) c5095tr.values = true := by
  decide +kernel
theorem c5095t_closed : every (GhostNGram.checkLocal c5095M c5095S 1) c5095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c5095tl c5095tr (by decide +kernel) c5095tl_closed c5095tr_closed
noncomputable def c5095 : VerifiedNonhalting4 := ⟨c5095M,
  GhostNGram.check_neverHalts c5095M c5095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5095t_closed)⟩
noncomputable def c5096M : Machine 4 := unpackMachine4 11713799497
noncomputable def c5096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c3f2000c00f03c40cd00c0c3033f0032
noncomputable def c5096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5096t⟩
theorem c5096t_closed : every (GhostNGram.checkLocal c5096M c5096S 1) c5096t.values = true := by
  decide +kernel
noncomputable def c5096 : VerifiedNonhalting4 := ⟨c5096M,
  GhostNGram.check_neverHalts c5096M c5096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5096t_closed)⟩
noncomputable def c5097M : Machine 4 := unpackMachine4 11713815497
noncomputable def c5097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd0f34cfc3ff00f13cc0cf000c0c300cc0ff0
noncomputable def c5097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0f0cc83f2000fc0f
noncomputable def c5097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5097tl c5097tr
noncomputable def c5097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5097t⟩
theorem c5097tl_closed : every (GhostNGram.checkLocal c5097M c5097S 1) c5097tl.values = true := by
  decide +kernel
theorem c5097tr_closed : every (GhostNGram.checkLocal c5097M c5097S 1) c5097tr.values = true := by
  decide +kernel
theorem c5097t_closed : every (GhostNGram.checkLocal c5097M c5097S 1) c5097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5097tl c5097tr (by decide +kernel) c5097tl_closed c5097tr_closed
noncomputable def c5097 : VerifiedNonhalting4 := ⟨c5097M,
  GhostNGram.check_neverHalts c5097M c5097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5097t_closed)⟩
noncomputable def c5098M : Machine 4 := unpackMachine4 11713831497
noncomputable def c5098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34ffc03c40cd33c0ff000c0c303cc0cfc
noncomputable def c5098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0f0cc83f2000fc0f
noncomputable def c5098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5098tl c5098tr
noncomputable def c5098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5098t⟩
theorem c5098tl_closed : every (GhostNGram.checkLocal c5098M c5098S 1) c5098tl.values = true := by
  decide +kernel
theorem c5098tr_closed : every (GhostNGram.checkLocal c5098M c5098S 1) c5098tr.values = true := by
  decide +kernel
theorem c5098t_closed : every (GhostNGram.checkLocal c5098M c5098S 1) c5098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5098tl c5098tr (by decide +kernel) c5098tl_closed c5098tr_closed
noncomputable def c5098 : VerifiedNonhalting4 := ⟨c5098M,
  GhostNGram.check_neverHalts c5098M c5098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5098t_closed)⟩
noncomputable def c5099M : Machine 4 := unpackMachine4 11713839497
noncomputable def c5099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c83f2c0cb0cd00c80f2c3c7cfc03c4c3c00c0c3033f00cd
noncomputable def c5099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f003cf03fc0f00f0c0cc03f00c0033fcbff2c00f303
noncomputable def c5099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5099tl c5099tr
noncomputable def c5099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5099t⟩
theorem c5099tl_closed : every (GhostNGram.checkLocal c5099M c5099S 1) c5099tl.values = true := by
  decide +kernel
theorem c5099tr_closed : every (GhostNGram.checkLocal c5099M c5099S 1) c5099tr.values = true := by
  decide +kernel
theorem c5099t_closed : every (GhostNGram.checkLocal c5099M c5099S 1) c5099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5099tl c5099tr (by decide +kernel) c5099tl_closed c5099tr_closed
noncomputable def c5099 : VerifiedNonhalting4 := ⟨c5099M,
  GhostNGram.check_neverHalts c5099M c5099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5099t_closed)⟩
noncomputable def c5100M : Machine 4 := unpackMachine4 11713855497
noncomputable def c5100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb0f103f70fd33f3cfc00c0c3030f00f1
noncomputable def c5100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fc03003f00f000f003cfc8ff2ffc8c03
noncomputable def c5100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5100tl c5100tr
noncomputable def c5100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5100t⟩
theorem c5100tl_closed : every (GhostNGram.checkLocal c5100M c5100S 1) c5100tl.values = true := by
  decide +kernel
theorem c5100tr_closed : every (GhostNGram.checkLocal c5100M c5100S 1) c5100tr.values = true := by
  decide +kernel
theorem c5100t_closed : every (GhostNGram.checkLocal c5100M c5100S 1) c5100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5100tl c5100tr (by decide +kernel) c5100tl_closed c5100tr_closed
noncomputable def c5100 : VerifiedNonhalting4 := ⟨c5100M,
  GhostNGram.check_neverHalts c5100M c5100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5100t_closed)⟩
noncomputable def c5101M : Machine 4 := unpackMachine4 11713879497
noncomputable def c5101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c3f2000c00f03c40fd00c0c3033f0032
noncomputable def c5101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5101t⟩
theorem c5101t_closed : every (GhostNGram.checkLocal c5101M c5101S 1) c5101t.values = true := by
  decide +kernel
noncomputable def c5101 : VerifiedNonhalting4 := ⟨c5101M,
  GhostNGram.check_neverHalts c5101M c5101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5101t_closed)⟩
noncomputable def c5102M : Machine 4 := unpackMachine4 11713895497
noncomputable def c5102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f103f4cfc3ff00f133c03f000c0c303cc0ff0
noncomputable def c5102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0f000c00f00c83320fc8c0f
noncomputable def c5102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5102tl c5102tr
noncomputable def c5102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5102t⟩
theorem c5102tl_closed : every (GhostNGram.checkLocal c5102M c5102S 1) c5102tl.values = true := by
  decide +kernel
theorem c5102tr_closed : every (GhostNGram.checkLocal c5102M c5102S 1) c5102tr.values = true := by
  decide +kernel
theorem c5102t_closed : every (GhostNGram.checkLocal c5102M c5102S 1) c5102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5102tl c5102tr (by decide +kernel) c5102tl_closed c5102tr_closed
noncomputable def c5102 : VerifiedNonhalting4 := ⟨c5102M,
  GhostNGram.check_neverHalts c5102M c5102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5102t_closed)⟩
noncomputable def c5103M : Machine 4 := unpackMachine4 11713903497
noncomputable def c5103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd0ff4ffc03c43f133c0ff000c0c303cc0cfc
noncomputable def c5103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0f0cc83f2000fc0f
noncomputable def c5103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5103tl c5103tr
noncomputable def c5103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5103t⟩
theorem c5103tl_closed : every (GhostNGram.checkLocal c5103M c5103S 1) c5103tl.values = true := by
  decide +kernel
theorem c5103tr_closed : every (GhostNGram.checkLocal c5103M c5103S 1) c5103tr.values = true := by
  decide +kernel
theorem c5103t_closed : every (GhostNGram.checkLocal c5103M c5103S 1) c5103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5103tl c5103tr (by decide +kernel) c5103tl_closed c5103tr_closed
noncomputable def c5103 : VerifiedNonhalting4 := ⟨c5103M,
  GhostNGram.check_neverHalts c5103M c5103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5103t_closed)⟩
noncomputable def c5104M : Machine 4 := unpackMachine4 11713911497
noncomputable def c5104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c3f2000c00f03c40fd00c0c3033f0032
noncomputable def c5104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5104t⟩
theorem c5104t_closed : every (GhostNGram.checkLocal c5104M c5104S 1) c5104t.values = true := by
  decide +kernel
noncomputable def c5104 : VerifiedNonhalting4 := ⟨c5104M,
  GhostNGram.check_neverHalts c5104M c5104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5104t_closed)⟩
noncomputable def c5105M : Machine 4 := unpackMachine4 11905767497
noncomputable def c5105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c3f200c0cfc03c4003
noncomputable def c5105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5105t⟩
theorem c5105t_closed : every (GhostNGram.checkLocal c5105M c5105S 1) c5105t.values = true := by
  decide +kernel
noncomputable def c5105 : VerifiedNonhalting4 := ⟨c5105M,
  GhostNGram.check_neverHalts c5105M c5105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5105t_closed)⟩
noncomputable def c5106M : Machine 4 := unpackMachine4 11969783497
noncomputable def c5106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0dc0c40f13034cfc00c0c3cf0f0031
noncomputable def c5106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c00333cbcf20fcbc03
noncomputable def c5106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c5106tl c5106tr
noncomputable def c5106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5106t⟩
theorem c5106tl_closed : every (GhostNGram.checkLocal c5106M c5106S 1) c5106tl.values = true := by
  decide +kernel
theorem c5106tr_closed : every (GhostNGram.checkLocal c5106M c5106S 1) c5106tr.values = true := by
  decide +kernel
theorem c5106t_closed : every (GhostNGram.checkLocal c5106M c5106S 1) c5106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c5106tl c5106tr (by decide +kernel) c5106tl_closed c5106tr_closed
noncomputable def c5106 : VerifiedNonhalting4 := ⟨c5106M,
  GhostNGram.check_neverHalts c5106M c5106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5106t_closed)⟩
noncomputable def c5107M : Machine 4 := unpackMachine4 11969815497
noncomputable def c5107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303cc030fc8003f00cc0d03c400d33f003000f0c3c00c40f2
noncomputable def c5107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5107t⟩
theorem c5107t_closed : every (GhostNGram.checkLocal c5107M c5107S 1) c5107t.values = true := by
  decide +kernel
noncomputable def c5107 : VerifiedNonhalting4 := ⟨c5107M,
  GhostNGram.check_neverHalts c5107M c5107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5107t_closed)⟩
noncomputable def c5108M : Machine 4 := unpackMachine4 11969823497
noncomputable def c5108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff00c3f2000c00f30340f10034cfc00c0c3c00c40f2
noncomputable def c5108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5108t⟩
theorem c5108t_closed : every (GhostNGram.checkLocal c5108M c5108S 1) c5108t.values = true := by
  decide +kernel
noncomputable def c5108 : VerifiedNonhalting4 := ⟨c5108M,
  GhostNGram.check_neverHalts c5108M c5108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5108t_closed)⟩
noncomputable def c5109M : Machine 4 := unpackMachine4 11969839497
noncomputable def c5109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc030fc8003003c0f13034cfc00c0c3c00c40f2
noncomputable def c5109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5109t⟩
theorem c5109t_closed : every (GhostNGram.checkLocal c5109M c5109S 1) c5109t.values = true := by
  decide +kernel
noncomputable def c5109 : VerifiedNonhalting4 := ⟨c5109M,
  GhostNGram.check_neverHalts c5109M c5109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5109t_closed)⟩
noncomputable def c5110M : Machine 4 := unpackMachine4 11969855497
noncomputable def c5110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d00c40f130f7c3c00c3c3030f0cfc
noncomputable def c5110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c003f3f40f20fcbc03
noncomputable def c5110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5110tl c5110tr
noncomputable def c5110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5110t⟩
theorem c5110tl_closed : every (GhostNGram.checkLocal c5110M c5110S 1) c5110tl.values = true := by
  decide +kernel
theorem c5110tr_closed : every (GhostNGram.checkLocal c5110M c5110S 1) c5110tr.values = true := by
  decide +kernel
theorem c5110t_closed : every (GhostNGram.checkLocal c5110M c5110S 1) c5110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5110tl c5110tr (by decide +kernel) c5110tl_closed c5110tr_closed
noncomputable def c5110 : VerifiedNonhalting4 := ⟨c5110M,
  GhostNGram.check_neverHalts c5110M c5110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5110t_closed)⟩
noncomputable def c5111M : Machine 4 := unpackMachine4 11969879497
noncomputable def c5111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc030fc8003003c0f130f4cfc00c0c3c00c40f2
noncomputable def c5111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5111t⟩
theorem c5111t_closed : every (GhostNGram.checkLocal c5111M c5111S 1) c5111t.values = true := by
  decide +kernel
noncomputable def c5111 : VerifiedNonhalting4 := ⟨c5111M,
  GhostNGram.check_neverHalts c5111M c5111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5111t_closed)⟩
noncomputable def c5112M : Machine 4 := unpackMachine4 11969895497
noncomputable def c5112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff00c3f2000c00f30f403103c40fc00c0c3c33f00f2
noncomputable def c5112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5112t⟩
theorem c5112t_closed : every (GhostNGram.checkLocal c5112M c5112S 1) c5112t.values = true := by
  decide +kernel
noncomputable def c5112 : VerifiedNonhalting4 := ⟨c5112M,
  GhostNGram.check_neverHalts c5112M c5112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5112t_closed)⟩
noncomputable def c5113M : Machine 4 := unpackMachine4 11969903497
noncomputable def c5113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f40f20fc4c3d3cf4ffc00c4f3c00c0c3c33f00f1
noncomputable def c5113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03cf0ffc3ffc3003ff03000fc03f30cc0f
noncomputable def c5113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5113tl c5113tr
noncomputable def c5113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5113t⟩
theorem c5113tl_closed : every (GhostNGram.checkLocal c5113M c5113S 1) c5113tl.values = true := by
  decide +kernel
theorem c5113tr_closed : every (GhostNGram.checkLocal c5113M c5113S 1) c5113tr.values = true := by
  decide +kernel
theorem c5113t_closed : every (GhostNGram.checkLocal c5113M c5113S 1) c5113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5113tl c5113tr (by decide +kernel) c5113tl_closed c5113tr_closed
noncomputable def c5113 : VerifiedNonhalting4 := ⟨c5113M,
  GhostNGram.check_neverHalts c5113M c5113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5113t_closed)⟩
noncomputable def c5114M : Machine 4 := unpackMachine4 11969919497
noncomputable def c5114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8c3d3cf40f233f003100c0c3c3cf00f1
noncomputable def c5114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf303fc0ffc3fcc3f00c303fc0c00f
noncomputable def c5114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c5114tl c5114tr
noncomputable def c5114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5114t⟩
theorem c5114tl_closed : every (GhostNGram.checkLocal c5114M c5114S 1) c5114tl.values = true := by
  decide +kernel
theorem c5114tr_closed : every (GhostNGram.checkLocal c5114M c5114S 1) c5114tr.values = true := by
  decide +kernel
theorem c5114t_closed : every (GhostNGram.checkLocal c5114M c5114S 1) c5114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c5114tl c5114tr (by decide +kernel) c5114tl_closed c5114tr_closed
noncomputable def c5114 : VerifiedNonhalting4 := ⟨c5114M,
  GhostNGram.check_neverHalts c5114M c5114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5114t_closed)⟩
noncomputable def c5115M : Machine 4 := unpackMachine4 12033799497
noncomputable def c5115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c3f2000c00f03c40cd00c0c3033f0032
noncomputable def c5115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5115t⟩
theorem c5115t_closed : every (GhostNGram.checkLocal c5115M c5115S 1) c5115t.values = true := by
  decide +kernel
noncomputable def c5115 : VerifiedNonhalting4 := ⟨c5115M,
  GhostNGram.check_neverHalts c5115M c5115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5115t_closed)⟩
noncomputable def c5116M : Machine 4 := unpackMachine4 12033815497
noncomputable def c5116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03ff0f003c3f2000cc0f0334cfc03c433000c0c303cc0032
noncomputable def c5116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5116t⟩
theorem c5116t_closed : every (GhostNGram.checkLocal c5116M c5116S 1) c5116t.values = true := by
  decide +kernel
noncomputable def c5116 : VerifiedNonhalting4 := ⟨c5116M,
  GhostNGram.check_neverHalts c5116M c5116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5116t_closed)⟩
noncomputable def c5117M : Machine 4 := unpackMachine4 12033831497
noncomputable def c5117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34ffc03c40cd33c0ff000c0c303cc0cfc
noncomputable def c5117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0f0cc83f2000fc0f
noncomputable def c5117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5117tl c5117tr
noncomputable def c5117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5117t⟩
theorem c5117tl_closed : every (GhostNGram.checkLocal c5117M c5117S 1) c5117tl.values = true := by
  decide +kernel
theorem c5117tr_closed : every (GhostNGram.checkLocal c5117M c5117S 1) c5117tr.values = true := by
  decide +kernel
theorem c5117t_closed : every (GhostNGram.checkLocal c5117M c5117S 1) c5117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5117tl c5117tr (by decide +kernel) c5117tl_closed c5117tr_closed
noncomputable def c5117 : VerifiedNonhalting4 := ⟨c5117M,
  GhostNGram.check_neverHalts c5117M c5117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5117t_closed)⟩
noncomputable def c5118M : Machine 4 := unpackMachine4 12033839497
noncomputable def c5118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03ff0f003c0030c0cc0f00c80f10334f3000c0c3033f03f2
noncomputable def c5118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5118t⟩
theorem c5118t_closed : every (GhostNGram.checkLocal c5118M c5118S 1) c5118t.values = true := by
  decide +kernel
noncomputable def c5118 : VerifiedNonhalting4 := ⟨c5118M,
  GhostNGram.check_neverHalts c5118M c5118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5118t_closed)⟩
noncomputable def c5119M : Machine 4 := unpackMachine4 12033879497
noncomputable def c5119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c3f2000c00f03c40fd00c0c3033f0032
noncomputable def c5119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5119t⟩
theorem c5119t_closed : every (GhostNGram.checkLocal c5119M c5119S 1) c5119t.values = true := by
  decide +kernel
noncomputable def c5119 : VerifiedNonhalting4 := ⟨c5119M,
  GhostNGram.check_neverHalts c5119M c5119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5119t_closed)⟩
noncomputable def c5120M : Machine 4 := unpackMachine4 12033895497
noncomputable def c5120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3ff00f10fc43f000c0c303cc0cfc
noncomputable def c5120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0f0fc8003003fc0f
noncomputable def c5120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5120tl c5120tr
noncomputable def c5120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5120t⟩
theorem c5120tl_closed : every (GhostNGram.checkLocal c5120M c5120S 1) c5120tl.values = true := by
  decide +kernel
theorem c5120tr_closed : every (GhostNGram.checkLocal c5120M c5120S 1) c5120tr.values = true := by
  decide +kernel
theorem c5120t_closed : every (GhostNGram.checkLocal c5120M c5120S 1) c5120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5120tl c5120tr (by decide +kernel) c5120tl_closed c5120tr_closed
noncomputable def c5120 : VerifiedNonhalting4 := ⟨c5120M,
  GhostNGram.check_neverHalts c5120M c5120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5120t_closed)⟩
noncomputable def c5121M : Machine 4 := unpackMachine4 12033903497
noncomputable def c5121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3203c43f103f4cfc00c0c303cc0ffc
noncomputable def c5121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f000c00f303cf0f
noncomputable def c5121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5121tl c5121tr
noncomputable def c5121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5121t⟩
theorem c5121tl_closed : every (GhostNGram.checkLocal c5121M c5121S 1) c5121tl.values = true := by
  decide +kernel
theorem c5121tr_closed : every (GhostNGram.checkLocal c5121M c5121S 1) c5121tr.values = true := by
  decide +kernel
theorem c5121t_closed : every (GhostNGram.checkLocal c5121M c5121S 1) c5121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5121tl c5121tr (by decide +kernel) c5121tl_closed c5121tr_closed
noncomputable def c5121 : VerifiedNonhalting4 := ⟨c5121M,
  GhostNGram.check_neverHalts c5121M c5121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5121t_closed)⟩
noncomputable def c5122M : Machine 4 := unpackMachine4 12033911497
noncomputable def c5122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c3f2000c00f03c40fd00c0c3033f0032
noncomputable def c5122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5122t⟩
theorem c5122t_closed : every (GhostNGram.checkLocal c5122M c5122S 1) c5122t.values = true := by
  decide +kernel
noncomputable def c5122 : VerifiedNonhalting4 := ⟨c5122M,
  GhostNGram.check_neverHalts c5122M c5122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5122t_closed)⟩
noncomputable def c5123M : Machine 4 := unpackMachine4 12033919497
noncomputable def c5123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd00c8ffc03c40fd33c0ff000c0c303cc0cfc
noncomputable def c5123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0f0fc80030f0fc0f
noncomputable def c5123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5123tl c5123tr
noncomputable def c5123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5123t⟩
theorem c5123tl_closed : every (GhostNGram.checkLocal c5123M c5123S 1) c5123tl.values = true := by
  decide +kernel
theorem c5123tr_closed : every (GhostNGram.checkLocal c5123M c5123S 1) c5123tr.values = true := by
  decide +kernel
theorem c5123t_closed : every (GhostNGram.checkLocal c5123M c5123S 1) c5123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5123tl c5123tr (by decide +kernel) c5123tl_closed c5123tr_closed
noncomputable def c5123 : VerifiedNonhalting4 := ⟨c5123M,
  GhostNGram.check_neverHalts c5123M c5123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5123t_closed)⟩
noncomputable def c5124M : Machine 4 := unpackMachine4 12225815497
noncomputable def c5124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ffc3c00f0fc8033303ccfc03c433000c0c303cc00cd
noncomputable def c5124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5124t⟩
theorem c5124t_closed : every (GhostNGram.checkLocal c5124M c5124S 1) c5124t.values = true := by
  decide +kernel
noncomputable def c5124 : VerifiedNonhalting4 := ⟨c5124M,
  GhostNGram.check_neverHalts c5124M c5124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5124t_closed)⟩
noncomputable def c5125M : Machine 4 := unpackMachine4 12225823497
noncomputable def c5125tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3ff030f3c3c3cc3f3000c0c30f0c3cf0
noncomputable def c5125tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0340f10034c0dfff003133f3cfc3ff0331
noncomputable def c5125tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c5125tll c5125tlr
noncomputable def c5125trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcd03c83f23337ccd3c37f0d0334fcd
noncomputable def c5125trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0ffccfcf3ffcfc0f
noncomputable def c5125tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c5125trl c5125trr
noncomputable def c5125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c5125tl c5125tr
noncomputable def c5125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5125t⟩
theorem c5125tll_closed : every (GhostNGram.checkLocal c5125M c5125S 1) c5125tll.values = true := by
  decide +kernel
theorem c5125tlr_closed : every (GhostNGram.checkLocal c5125M c5125S 1) c5125tlr.values = true := by
  decide +kernel
theorem c5125tl_closed : every (GhostNGram.checkLocal c5125M c5125S 1) c5125tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c5125tll c5125tlr (by decide +kernel) c5125tll_closed c5125tlr_closed
theorem c5125trl_closed : every (GhostNGram.checkLocal c5125M c5125S 1) c5125trl.values = true := by
  decide +kernel
theorem c5125trr_closed : every (GhostNGram.checkLocal c5125M c5125S 1) c5125trr.values = true := by
  decide +kernel
theorem c5125tr_closed : every (GhostNGram.checkLocal c5125M c5125S 1) c5125tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c5125trl c5125trr (by decide +kernel) c5125trl_closed c5125trr_closed
theorem c5125t_closed : every (GhostNGram.checkLocal c5125M c5125S 1) c5125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c5125tl c5125tr (by decide +kernel) c5125tl_closed c5125tr_closed
noncomputable def c5125 : VerifiedNonhalting4 := ⟨c5125M,
  GhostNGram.check_neverHalts c5125M c5125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5125t_closed)⟩
noncomputable def c5126M : Machine 4 := unpackMachine4 12225831497
noncomputable def c5126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34ffc03c40cd33c0ff000c0c303cc0cfc
noncomputable def c5126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0f0fc8033003fc0f
noncomputable def c5126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5126tl c5126tr
noncomputable def c5126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5126t⟩
theorem c5126tl_closed : every (GhostNGram.checkLocal c5126M c5126S 1) c5126tl.values = true := by
  decide +kernel
theorem c5126tr_closed : every (GhostNGram.checkLocal c5126M c5126S 1) c5126tr.values = true := by
  decide +kernel
theorem c5126t_closed : every (GhostNGram.checkLocal c5126M c5126S 1) c5126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5126tl c5126tr (by decide +kernel) c5126tl_closed c5126tr_closed
noncomputable def c5126 : VerifiedNonhalting4 := ⟨c5126M,
  GhostNGram.check_neverHalts c5126M c5126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5126t_closed)⟩
noncomputable def c5127M : Machine 4 := unpackMachine4 12225895497
noncomputable def c5127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3ff00f10fc43f000c0c303cc0cfc
noncomputable def c5127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f00cc00f303cf0f
noncomputable def c5127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5127tl c5127tr
noncomputable def c5127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5127t⟩
theorem c5127tl_closed : every (GhostNGram.checkLocal c5127M c5127S 1) c5127tl.values = true := by
  decide +kernel
theorem c5127tr_closed : every (GhostNGram.checkLocal c5127M c5127S 1) c5127tr.values = true := by
  decide +kernel
theorem c5127t_closed : every (GhostNGram.checkLocal c5127M c5127S 1) c5127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5127tl c5127tr (by decide +kernel) c5127tl_closed c5127tr_closed
noncomputable def c5127 : VerifiedNonhalting4 := ⟨c5127M,
  GhostNGram.check_neverHalts c5127M c5127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5127t_closed)⟩
noncomputable def c5128M : Machine 4 := unpackMachine4 12225903497
noncomputable def c5128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f10fc4cfc00c0c303cc0ffc
noncomputable def c5128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f00cc00f303cf0f
noncomputable def c5128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5128tl c5128tr
noncomputable def c5128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5128t⟩
theorem c5128tl_closed : every (GhostNGram.checkLocal c5128M c5128S 1) c5128tl.values = true := by
  decide +kernel
theorem c5128tr_closed : every (GhostNGram.checkLocal c5128M c5128S 1) c5128tr.values = true := by
  decide +kernel
theorem c5128t_closed : every (GhostNGram.checkLocal c5128M c5128S 1) c5128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5128tl c5128tr (by decide +kernel) c5128tl_closed c5128tr_closed
noncomputable def c5128 : VerifiedNonhalting4 := ⟨c5128M,
  GhostNGram.check_neverHalts c5128M c5128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5128t_closed)⟩
noncomputable def c5129M : Machine 4 := unpackMachine4 12225911497
noncomputable def c5129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c033003cc0f03c40fd00c0c3033f03f2
noncomputable def c5129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5129t⟩
theorem c5129t_closed : every (GhostNGram.checkLocal c5129M c5129S 1) c5129t.values = true := by
  decide +kernel
noncomputable def c5129 : VerifiedNonhalting4 := ⟨c5129M,
  GhostNGram.check_neverHalts c5129M c5129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5129t_closed)⟩
noncomputable def c5130M : Machine 4 := unpackMachine4 12292967497
noncomputable def c5130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff203c70f10fcbcfc30c703c00c003c33f3c31
noncomputable def c5130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff0cc00fc03c033c0cccce033b0cef338c33
noncomputable def c5130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5130tl c5130tr
noncomputable def c5130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5130t⟩
theorem c5130tl_closed : every (GhostNGram.checkLocal c5130M c5130S 1) c5130tl.values = true := by
  decide +kernel
theorem c5130tr_closed : every (GhostNGram.checkLocal c5130M c5130S 1) c5130tr.values = true := by
  decide +kernel
theorem c5130t_closed : every (GhostNGram.checkLocal c5130M c5130S 1) c5130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5130tl c5130tr (by decide +kernel) c5130tl_closed c5130tr_closed
noncomputable def c5130 : VerifiedNonhalting4 := ⟨c5130M,
  GhostNGram.check_neverHalts c5130M c5130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5130t_closed)⟩
noncomputable def c5131M : Machine 4 := unpackMachine4 12302567497
noncomputable def c5131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c033003cc0f03c43f200c0cfc30c40ce
noncomputable def c5131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5131t⟩
theorem c5131t_closed : every (GhostNGram.checkLocal c5131M c5131S 1) c5131t.values = true := by
  decide +kernel
noncomputable def c5131 : VerifiedNonhalting4 := ⟨c5131M,
  GhostNGram.check_neverHalts c5131M c5131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5131t_closed)⟩
noncomputable def c5132M : Machine 4 := unpackMachine4 12308967497
noncomputable def c5132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ffc3c00f0338033303cf3103c4cfc00c033030c43f2
noncomputable def c5132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5132t⟩
theorem c5132t_closed : every (GhostNGram.checkLocal c5132M c5132S 1) c5132t.values = true := by
  decide +kernel
noncomputable def c5132 : VerifiedNonhalting4 := ⟨c5132M,
  GhostNGram.check_neverHalts c5132M c5132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5132t_closed)⟩
noncomputable def c5133M : Machine 4 := unpackMachine4 12318567497
noncomputable def c5133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x338cf13fc43f230c4f3100c0cfc3ff00f1
noncomputable def c5133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0f00cc333003fc0f
noncomputable def c5133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c5133tl c5133tr
noncomputable def c5133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5133t⟩
theorem c5133tl_closed : every (GhostNGram.checkLocal c5133M c5133S 1) c5133tl.values = true := by
  decide +kernel
theorem c5133tr_closed : every (GhostNGram.checkLocal c5133M c5133S 1) c5133tr.values = true := by
  decide +kernel
theorem c5133t_closed : every (GhostNGram.checkLocal c5133M c5133S 1) c5133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c5133tl c5133tr (by decide +kernel) c5133tl_closed c5133tr_closed
noncomputable def c5133 : VerifiedNonhalting4 := ⟨c5133M,
  GhostNGram.check_neverHalts c5133M c5133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5133t_closed)⟩
noncomputable def c5134M : Machine 4 := unpackMachine4 12324967497
noncomputable def c5134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303c03333fbcfef0cc3f2f0c40f133f003030f3c3c30c40fe
noncomputable def c5134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5134t⟩
theorem c5134t_closed : every (GhostNGram.checkLocal c5134M c5134S 1) c5134t.values = true := by
  decide +kernel
noncomputable def c5134 : VerifiedNonhalting4 := ⟨c5134M,
  GhostNGram.check_neverHalts c5134M c5134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5134t_closed)⟩
noncomputable def c5135M : Machine 4 := unpackMachine4 12334567497
noncomputable def c5135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c033003cc0f03c43f200c0cfc30c40fe
noncomputable def c5135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5135t⟩
theorem c5135t_closed : every (GhostNGram.checkLocal c5135M c5135S 1) c5135t.values = true := by
  decide +kernel
noncomputable def c5135 : VerifiedNonhalting4 := ⟨c5135M,
  GhostNGram.check_neverHalts c5135M c5135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5135t_closed)⟩
noncomputable def c5136M : Machine 4 := unpackMachine4 12340967497
noncomputable def c5136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f23cc40f10fc4ffc00c03f033f0c31
noncomputable def c5136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f00cc00f303cf0f
noncomputable def c5136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c5136tl c5136tr
noncomputable def c5136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5136t⟩
theorem c5136tl_closed : every (GhostNGram.checkLocal c5136M c5136S 1) c5136tl.values = true := by
  decide +kernel
theorem c5136tr_closed : every (GhostNGram.checkLocal c5136M c5136S 1) c5136tr.values = true := by
  decide +kernel
theorem c5136t_closed : every (GhostNGram.checkLocal c5136M c5136S 1) c5136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c5136tl c5136tr (by decide +kernel) c5136tl_closed c5136tr_closed
noncomputable def c5136 : VerifiedNonhalting4 := ⟨c5136M,
  GhostNGram.check_neverHalts c5136M c5136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5136t_closed)⟩
noncomputable def c5137M : Machine 4 := unpackMachine4 12344167497
noncomputable def c5137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f10fc4c3100c0cfc3ff0f31
noncomputable def c5137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f00cc00f303cf0f
noncomputable def c5137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c5137tl c5137tr
noncomputable def c5137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5137t⟩
theorem c5137tl_closed : every (GhostNGram.checkLocal c5137M c5137S 1) c5137tl.values = true := by
  decide +kernel
theorem c5137tr_closed : every (GhostNGram.checkLocal c5137M c5137S 1) c5137tr.values = true := by
  decide +kernel
theorem c5137t_closed : every (GhostNGram.checkLocal c5137M c5137S 1) c5137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c5137tl c5137tr (by decide +kernel) c5137tl_closed c5137tr_closed
noncomputable def c5137 : VerifiedNonhalting4 := ⟨c5137M,
  GhostNGram.check_neverHalts c5137M c5137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5137t_closed)⟩
noncomputable def c5138M : Machine 4 := unpackMachine4 12347367497
noncomputable def c5138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c033003cc0f03c43f200c0cfc30c40fe
noncomputable def c5138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5138t⟩
theorem c5138t_closed : every (GhostNGram.checkLocal c5138M c5138S 1) c5138t.values = true := by
  decide +kernel
noncomputable def c5138 : VerifiedNonhalting4 := ⟨c5138M,
  GhostNGram.check_neverHalts c5138M c5138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5138t_closed)⟩
noncomputable def c5139M : Machine 4 := unpackMachine4 12353775497
noncomputable def c5139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cb0f13337ccd33f3cfc00c3c30c0f00f1
noncomputable def c5139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fc33003f00f00cf033cfc8ff2ffc8c33
noncomputable def c5139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5139tl c5139tr
noncomputable def c5139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5139t⟩
theorem c5139tl_closed : every (GhostNGram.checkLocal c5139M c5139S 1) c5139tl.values = true := by
  decide +kernel
theorem c5139tr_closed : every (GhostNGram.checkLocal c5139M c5139S 1) c5139tr.values = true := by
  decide +kernel
theorem c5139t_closed : every (GhostNGram.checkLocal c5139M c5139S 1) c5139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5139tl c5139tr (by decide +kernel) c5139tl_closed c5139tr_closed
noncomputable def c5139 : VerifiedNonhalting4 := ⟨c5139M,
  GhostNGram.check_neverHalts c5139M c5139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5139t_closed)⟩
noncomputable def c5140M : Machine 4 := unpackMachine4 12353783497
noncomputable def c5140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c8ccdc3c700df337cfc00c4c3c00c3c3033f00f1
noncomputable def c5140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c00f30cfc33c03fff200cf3f2c3c83f23fcb033
noncomputable def c5140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c5140tl c5140tr
noncomputable def c5140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5140t⟩
theorem c5140tl_closed : every (GhostNGram.checkLocal c5140M c5140S 1) c5140tl.values = true := by
  decide +kernel
theorem c5140tr_closed : every (GhostNGram.checkLocal c5140M c5140S 1) c5140tr.values = true := by
  decide +kernel
theorem c5140t_closed : every (GhostNGram.checkLocal c5140M c5140S 1) c5140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c5140tl c5140tr (by decide +kernel) c5140tl_closed c5140tr_closed
noncomputable def c5140 : VerifiedNonhalting4 := ⟨c5140M,
  GhostNGram.check_neverHalts c5140M c5140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5140t_closed)⟩
noncomputable def c5141M : Machine 4 := unpackMachine4 12353799497
noncomputable def c5141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f00f303fc3300ccc33003fc32f334c3203c4030f0c0cfc33343f2
noncomputable def c5141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5141t⟩
theorem c5141t_closed : every (GhostNGram.checkLocal c5141M c5141S 1) c5141t.values = true := by
  decide +kernel
noncomputable def c5141 : VerifiedNonhalting4 := ⟨c5141M,
  GhostNGram.check_neverHalts c5141M c5141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5141t_closed)⟩
noncomputable def c5142M : Machine 4 := unpackMachine4 12353823497
noncomputable def c5142tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x1d365755a55a55e074d95c000030b841d365769e39a55e074d95c3695695781d365739a55a55e000001cc85a7931400026300000c850000001c00000d3140000000000000c0172e51c00000030000000769e39a4c5074d95c000369578
noncomputable def c5142tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x74d9003695697401d365e39a55a5d00000778e69e393400001da55a78e4d0074d90da78e6974000001569e39a1d00000000c85a789595cb9400000da1d00000069e39a1404000000c85a7850100000039a78e687474d95c00da78e2d
noncomputable def c5142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 50433) c5142tll c5142tlr
noncomputable def c5142trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x74d900369e5ce801d365e39a7973a0000000000c51c08000001e39a1470200000085a7851c08000024000c85a8d4d95cb0000da7a5400074ce69569e650001d369e39a799400074c369569e650001d355a55a799595cb94000000702
noncomputable def c5142trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x74d569e3996b0001d300c85a65ec00001c00003104f0001d30da78e65ac00074ce69e3996b0001d3000000303c000000000c41c1f0074d90003215da8000024000c4237200000000c41c240d36572c000002533
noncomputable def c5142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 8222535936612154) c5142trl c5142trr
noncomputable def c5142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 8222535936465501) c5142tl c5142tr
noncomputable def c5142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 4 6 0x32132169e69569e78e69e00369e00c85a55a55a39a55a0da55a69e39a0000da69569578e69500369500031055a78e39a78e0da78e00000c000003000000), (unpackWindows 8 4 6 0x6572e50074d91d36570001d34d95cb000009000007000000), c5142t⟩
theorem c5142tll_closed : every (GhostNGram.checkLocal c5142M c5142S 3) c5142tll.values = true := by
  decide +kernel
theorem c5142tlr_closed : every (GhostNGram.checkLocal c5142M c5142S 3) c5142tlr.values = true := by
  decide +kernel
theorem c5142tl_closed : every (GhostNGram.checkLocal c5142M c5142S 3) c5142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 50433) c5142tll c5142tlr (by decide +kernel) c5142tll_closed c5142tlr_closed
theorem c5142trl_closed : every (GhostNGram.checkLocal c5142M c5142S 3) c5142trl.values = true := by
  decide +kernel
theorem c5142trr_closed : every (GhostNGram.checkLocal c5142M c5142S 3) c5142trr.values = true := by
  decide +kernel
theorem c5142tr_closed : every (GhostNGram.checkLocal c5142M c5142S 3) c5142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8222535936612154) c5142trl c5142trr (by decide +kernel) c5142trl_closed c5142trr_closed
theorem c5142t_closed : every (GhostNGram.checkLocal c5142M c5142S 3) c5142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8222535936465501) c5142tl c5142tr (by decide +kernel) c5142tl_closed c5142tr_closed
noncomputable def c5142 : VerifiedNonhalting4 := ⟨c5142M,
  GhostNGram.check_neverHalts c5142M c5142S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5142t_closed)⟩
noncomputable def c5143M : Machine 4 := unpackMachine4 12353839497
noncomputable def c5143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd30c8ffc03c4ccdf3c3ff000c3c30fcc0cfc
noncomputable def c5143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf303fc0f0fc8033003c30f
noncomputable def c5143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c5143tl c5143tr
noncomputable def c5143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5143t⟩
theorem c5143tl_closed : every (GhostNGram.checkLocal c5143M c5143S 1) c5143tl.values = true := by
  decide +kernel
theorem c5143tr_closed : every (GhostNGram.checkLocal c5143M c5143S 1) c5143tr.values = true := by
  decide +kernel
theorem c5143t_closed : every (GhostNGram.checkLocal c5143M c5143S 1) c5143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c5143tl c5143tr (by decide +kernel) c5143tl_closed c5143tr_closed
noncomputable def c5143 : VerifiedNonhalting4 := ⟨c5143M,
  GhostNGram.check_neverHalts c5143M c5143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5143t_closed)⟩
noncomputable def c5144M : Machine 4 := unpackMachine4 12353855497
noncomputable def c5144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f00cfc320fcbc33f3f40f133f7c3c00c3c3033f0c32
noncomputable def c5144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5144t⟩
theorem c5144t_closed : every (GhostNGram.checkLocal c5144M c5144S 1) c5144t.values = true := by
  decide +kernel
noncomputable def c5144 : VerifiedNonhalting4 := ⟨c5144M,
  GhostNGram.check_neverHalts c5144M c5144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5144t_closed)⟩
noncomputable def c5145M : Machine 4 := unpackMachine4 12353879497
noncomputable def c5145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c3f200cc00f03c4cfd00c3c3033f0c32
noncomputable def c5145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5145t⟩
theorem c5145t_closed : every (GhostNGram.checkLocal c5145M c5145S 1) c5145t.values = true := by
  decide +kernel
noncomputable def c5145 : VerifiedNonhalting4 := ⟨c5145M,
  GhostNGram.check_neverHalts c5145M c5145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5145t_closed)⟩
noncomputable def c5146M : Machine 4 := unpackMachine4 12353895497
noncomputable def c5146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff4c323ff00f133f7ff033f3f3000c3c30f3c03fc
noncomputable def c5146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33fc0f0c3c00f0fc8033303cf0f
noncomputable def c5146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c5146tl c5146tr
noncomputable def c5146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5146t⟩
theorem c5146tl_closed : every (GhostNGram.checkLocal c5146M c5146S 1) c5146tl.values = true := by
  decide +kernel
theorem c5146tr_closed : every (GhostNGram.checkLocal c5146M c5146S 1) c5146tr.values = true := by
  decide +kernel
theorem c5146t_closed : every (GhostNGram.checkLocal c5146M c5146S 1) c5146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c5146tl c5146tr (by decide +kernel) c5146tl_closed c5146tr_closed
noncomputable def c5146 : VerifiedNonhalting4 := ⟨c5146M,
  GhostNGram.check_neverHalts c5146M c5146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5146t_closed)⟩
noncomputable def c5147M : Machine 4 := unpackMachine4 12353903497
noncomputable def c5147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd0ff4ffc03c43f1f3c3ff000c3c30fcc0cfc
noncomputable def c5147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0f00cc00f30c8f320fc8c0f
noncomputable def c5147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5147tl c5147tr
noncomputable def c5147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5147t⟩
theorem c5147tl_closed : every (GhostNGram.checkLocal c5147M c5147S 1) c5147tl.values = true := by
  decide +kernel
theorem c5147tr_closed : every (GhostNGram.checkLocal c5147M c5147S 1) c5147tr.values = true := by
  decide +kernel
theorem c5147t_closed : every (GhostNGram.checkLocal c5147M c5147S 1) c5147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5147tl c5147tr (by decide +kernel) c5147tl_closed c5147tr_closed
noncomputable def c5147 : VerifiedNonhalting4 := ⟨c5147M,
  GhostNGram.check_neverHalts c5147M c5147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5147t_closed)⟩
noncomputable def c5148M : Machine 4 := unpackMachine4 12353919497
noncomputable def c5148t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3cf00ffc03c000f000cc0f330c03c03f20c3f430323c3f000303c0c030fc003c433f2
noncomputable def c5148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c5148t⟩
theorem c5148t_closed : every (GhostNGram.checkLocal c5148M c5148S 2) c5148t.values = true := by
  decide +kernel
noncomputable def c5148 : VerifiedNonhalting4 := ⟨c5148M,
  GhostNGram.check_neverHalts c5148M c5148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5148t_closed)⟩
noncomputable def c5149M : Machine 4 := unpackMachine4 12545767497
noncomputable def c5149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccff03c00f303cf0f0fc80f10fc4cfc00c00f03ff0033
noncomputable def c5149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5149t⟩
theorem c5149t_closed : every (GhostNGram.checkLocal c5149M c5149S 1) c5149t.values = true := by
  decide +kernel
noncomputable def c5149 : VerifiedNonhalting4 := ⟨c5149M,
  GhostNGram.check_neverHalts c5149M c5149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5149t_closed)⟩
noncomputable def c5150M : Machine 4 := unpackMachine4 12609767497
noncomputable def c5150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c3f200c0cfc03c4033
noncomputable def c5150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5150t⟩
theorem c5150t_closed : every (GhostNGram.checkLocal c5150M c5150S 1) c5150t.values = true := by
  decide +kernel
noncomputable def c5150 : VerifiedNonhalting4 := ⟨c5150M,
  GhostNGram.check_neverHalts c5150M c5150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5150t_closed)⟩
noncomputable def c5151M : Machine 4 := unpackMachine4 12692967497
noncomputable def c5151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce3f383f203c40f23338f3c33f0c3c00c03300cf0ffc
noncomputable def c5151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3cf0f303fc0ffc3cff3ffcccf3f0cff33f3cc00f
noncomputable def c5151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c5151tl c5151tr
noncomputable def c5151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5151t⟩
theorem c5151tl_closed : every (GhostNGram.checkLocal c5151M c5151S 1) c5151tl.values = true := by
  decide +kernel
theorem c5151tr_closed : every (GhostNGram.checkLocal c5151M c5151S 1) c5151tr.values = true := by
  decide +kernel
theorem c5151t_closed : every (GhostNGram.checkLocal c5151M c5151S 1) c5151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c5151tl c5151tr (by decide +kernel) c5151tl_closed c5151tr_closed
noncomputable def c5151 : VerifiedNonhalting4 := ⟨c5151M,
  GhostNGram.check_neverHalts c5151M c5151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5151t_closed)⟩
noncomputable def c5152M : Machine 4 := unpackMachine4 12724967497
noncomputable def c5152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f0cccfe03c83f23ff83fc3ff0f3c00c0c3c33f00f1
noncomputable def c5152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33fc0f0c3c00ff3cfff3303cf0f
noncomputable def c5152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c5152tl c5152tr
noncomputable def c5152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5152t⟩
theorem c5152tl_closed : every (GhostNGram.checkLocal c5152M c5152S 1) c5152tl.values = true := by
  decide +kernel
theorem c5152tr_closed : every (GhostNGram.checkLocal c5152M c5152S 1) c5152tr.values = true := by
  decide +kernel
theorem c5152t_closed : every (GhostNGram.checkLocal c5152M c5152S 1) c5152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c5152tl c5152tr (by decide +kernel) c5152tl_closed c5152tr_closed
noncomputable def c5152 : VerifiedNonhalting4 := ⟨c5152M,
  GhostNGram.check_neverHalts c5152M c5152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5152t_closed)⟩
noncomputable def c5153M : Machine 4 := unpackMachine4 14209775497
noncomputable def c5153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333703103c70f1f0f0cfc00c3c30c0f3cfc
noncomputable def c5153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffc8c03f00f3f233cbcf20fc8ff2
noncomputable def c5153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5153tl c5153tr
noncomputable def c5153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5153t⟩
theorem c5153tl_closed : every (GhostNGram.checkLocal c5153M c5153S 1) c5153tl.values = true := by
  decide +kernel
theorem c5153tr_closed : every (GhostNGram.checkLocal c5153M c5153S 1) c5153tr.values = true := by
  decide +kernel
theorem c5153t_closed : every (GhostNGram.checkLocal c5153M c5153S 1) c5153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5153tl c5153tr (by decide +kernel) c5153tl_closed c5153tr_closed
noncomputable def c5153 : VerifiedNonhalting4 := ⟨c5153M,
  GhostNGram.check_neverHalts c5153M c5153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5153t_closed)⟩
noncomputable def c5154M : Machine 4 := unpackMachine4 14273775497
noncomputable def c5154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337cfc03c70f100f303c00c0c30f0c0cfc
noncomputable def c5154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3fcbff2300c3f23337ccdc0cb3f2
noncomputable def c5154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c5154tl c5154tr
noncomputable def c5154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5154t⟩
theorem c5154tl_closed : every (GhostNGram.checkLocal c5154M c5154S 1) c5154tl.values = true := by
  decide +kernel
theorem c5154tr_closed : every (GhostNGram.checkLocal c5154M c5154S 1) c5154tr.values = true := by
  decide +kernel
theorem c5154t_closed : every (GhostNGram.checkLocal c5154M c5154S 1) c5154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c5154tl c5154tr (by decide +kernel) c5154tl_closed c5154tr_closed
noncomputable def c5154 : VerifiedNonhalting4 := ⟨c5154M,
  GhostNGram.check_neverHalts c5154M c5154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5154t_closed)⟩
noncomputable def c5155M : Machine 4 := unpackMachine4 14529775497
noncomputable def c5155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340f1c3c4cfc00c3c30c0f3cfc
noncomputable def c5155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffff2300f3f23337ccd0fc8ff2
noncomputable def c5155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c5155tl c5155tr
noncomputable def c5155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5155t⟩
theorem c5155tl_closed : every (GhostNGram.checkLocal c5155M c5155S 1) c5155tl.values = true := by
  decide +kernel
theorem c5155tr_closed : every (GhostNGram.checkLocal c5155M c5155S 1) c5155tr.values = true := by
  decide +kernel
theorem c5155t_closed : every (GhostNGram.checkLocal c5155M c5155S 1) c5155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c5155tl c5155tr (by decide +kernel) c5155tl_closed c5155tr_closed
noncomputable def c5155 : VerifiedNonhalting4 := ⟨c5155M,
  GhostNGram.check_neverHalts c5155M c5155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5155t_closed)⟩
noncomputable def c5156M : Machine 4 := unpackMachine4 14913775497
noncomputable def c5156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffff230cf3f2f0c83f23fc8ccd03c70f133f0030f0c303cf3f3ccd
noncomputable def c5156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5156t⟩
theorem c5156t_closed : every (GhostNGram.checkLocal c5156M c5156S 1) c5156t.values = true := by
  decide +kernel
noncomputable def c5156 : VerifiedNonhalting4 := ⟨c5156M,
  GhostNGram.check_neverHalts c5156M c5156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5156t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
