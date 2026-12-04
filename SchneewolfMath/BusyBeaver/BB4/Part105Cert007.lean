import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part105
noncomputable def c1042M : Machine 4 := unpackMachine4 21871944817
noncomputable def c1042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1f3043c1cf070c100c30300304cc1
noncomputable def c1042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30fbc0303ff0fd00f703d03f4c32
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1042t⟩
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tl.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tr.values = true := by
  decide +kernel
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 22511944817
noncomputable def c1043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3303fcc3ef3f4c32f0f803d03f40c100c3c300f04cfd
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1043t⟩
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  decide +kernel
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 23107144837
noncomputable def c1044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc320fc83c30f300c100c000c033003d
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1044t⟩
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  decide +kernel
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 23107144897
noncomputable def c1045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff0fc83c300fc03d30c83cc00c00cc03040f2
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1045t⟩
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  decide +kernel
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 23107144937
noncomputable def c1046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff0fc8f3233c8ff20cf40c100f40cc00c03300f30c32
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1046t⟩
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  decide +kernel
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 23254344817
noncomputable def c1047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff03383f23fc83ce3cc833d30c80c100c033000f4cf2
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1047t⟩
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  decide +kernel
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 23427144817
noncomputable def c1048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcff233c83f20f0c33d30c80c100c033000f4f32
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1048t⟩
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  decide +kernel
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 23747144837
noncomputable def c1049tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303200fcb00c1fcf3000c1000f433ccccf30c0cc000c3000cf0330f3cc
noncomputable def c1049tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff00ffcffccfff3fffcccff3f3fcc0ff330fcbc3f2c3fcc3ff3
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1049t⟩
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049tl.values = true := by
  decide +kernel
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049tr.values = true := by
  decide +kernel
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 23747144897
noncomputable def c1050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0fcff20fcc0ff33c803d30c8fcc00c0ccc03043f2
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1050t⟩
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  decide +kernel
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 23747144937
noncomputable def c1051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fcc0ff0fc8f3233c8ff20cf40c100f4ccc00c030c3f30c32
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1051t⟩
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  decide +kernel
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 23958344817
noncomputable def c1052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f33fc83ce03fccf230c8f3200f40300cc00c10cf43f2
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1052t⟩
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  decide +kernel
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 24073544817
noncomputable def c1053tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x22e8f9be2d691b000089db46c00022748ba00ef8b50000d48c804002000058d000000006000003da91800000000c8040023da958d
noncomputable def c1053tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5d22001ecf80003e6f692011677b6898045cdeda2601160000e0a3688000382b46c03be33691b3e6f8cdb46cf9be33400000ef692
noncomputable def c1053tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2824747284685) c1053tll c1053tlr
noncomputable def c1053trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x77b520e36880ef9da5d22f9be76a368be6f9da8da337cecf8045be6f9d25d2277cecfa3689df3b3e5d2337cecf974880ef9da
noncomputable def c1053trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb46d37cdf1ed1b1df37c722e937cdf1e91b4df37c7b46c001df1c8ba1df37c70008001debc0024df37afa46c001df1e91b1df37c7
noncomputable def c1053tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81712259) c1053trl c1053trr
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2433233222462) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4df33be6f9bc077cded3bdaf6a40038000), (unpackWindows 8 3 5 0xb46d48d88ba46d15d22022c0020000), c1053t⟩
theorem c1053tll_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053tll.values = true := by
  decide +kernel
theorem c1053tlr_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053tlr.values = true := by
  decide +kernel
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2824747284685) c1053tll c1053tlr (by decide +kernel) c1053tll_closed c1053tlr_closed
theorem c1053trl_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053trl.values = true := by
  decide +kernel
theorem c1053trr_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053trr.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81712259) c1053trl c1053trr (by decide +kernel) c1053trl_closed c1053trr_closed
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2433233222462) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 24076744817
noncomputable def c1054tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x800016340024de958d5f2803eefe000000032010000f48c80798580fbbf0245803eefc004580fbbf0000000006000004de91808e1603eefc311600fbbf0
noncomputable def c1054tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x311c00fb5dd5f3003ed7748be1f77c51c2f87ddf14491c00fb5dd01227ddf0c63889f77c3124707dde2b711c1f778ad5f307dde2b79889f77c31
noncomputable def c1054tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 569866413) c1054tll c1054tlr
noncomputable def c1054trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x17ca0007f4e012203ed97b94f0000a1e011679bf8988be00f3a3e000003cde4b0be0000a1e5f280000e099ca0000382a7a80000e0a2ce0000a1e
noncomputable def c1054trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22ce0007dd3e53c001f74c00200079af22f8001f74f0be0007dd32458001f9bb1160007e6ee62203ed97a3858007e6ee616001f9b80001e6f483
noncomputable def c1054tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2441824155230) c1054trl c1054trr
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18656265090) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7d80f33cdf37a40038000), (unpackWindows 18 3 5 0x394f459cc2f845f17cc62382470be53988c711012388b0916730b8e16022c0020000), c1054t⟩
theorem c1054tll_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054tll.values = true := by
  decide +kernel
theorem c1054tlr_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054tlr.values = true := by
  decide +kernel
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 569866413) c1054tll c1054tlr (by decide +kernel) c1054tll_closed c1054tlr_closed
theorem c1054trl_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054trl.values = true := by
  decide +kernel
theorem c1054trr_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054trr.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2441824155230) c1054trl c1054trr (by decide +kernel) c1054trl_closed c1054trr_closed
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18656265090) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 24079944817
noncomputable def c1055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf20fc80fd0ff4c3203043c100c0cf00fc003d
noncomputable def c1055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc0cc3f33038cce3f3b03f
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1055t⟩
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tl.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tr.values = true := by
  decide +kernel
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 24105544817
noncomputable def c1056tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x23da958dbc76000227400000032010000d48c804002000058d990800008073320000201000000006000003da918021080000806b998000201
noncomputable def c1056tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x200077afbc76001df1d7788007dbe5de203bebb80001ded483000003bda4a35c800099ebc6a001f2f404580003828ee20000e080459dedba6
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 600088443061) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xef3bdaf6a40038000), (unpackWindows 12 3 5 0xbc771ae48bbde35ae66bbc4045e664990842100020000), c1056t⟩
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tl.values = true := by
  decide +kernel
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tr.values = true := by
  decide +kernel
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 600088443061) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 24108744817
noncomputable def c1057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83fd30cbc320f0403d00c03f003040fd
noncomputable def c1057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc3f303fccff0ff8ffef0f8cfef3fbffe
noncomputable def c1057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1057tl c1057tr
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1057t⟩
theorem c1057tl_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057tl.values = true := by
  decide +kernel
theorem c1057tr_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057tr.values = true := by
  decide +kernel
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1057tl c1057tr (by decide +kernel) c1057tl_closed c1057tr_closed
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 24111944817
noncomputable def c1058tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f200ff40ffd0c0c80fc1000c00ff000304003d
noncomputable def c1058tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffcf0ff3cffcf03f0cff83ffe03fcc00ff
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1058t⟩
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tl.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tr.values = true := by
  decide +kernel
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 24387144837
noncomputable def c1059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc320f0c0c100c000c033003d
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1059t⟩
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  decide +kernel
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 24387144857
noncomputable def c1060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30c83c30304030033003d
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1060t⟩
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  decide +kernel
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 24387144897
noncomputable def c1061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fc003030c3c3030403d00c000c0330c32
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1061t⟩
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  decide +kernel
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 24387144937
noncomputable def c1062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff3fc8f3233c83c30cf40c100f40cc00c03300f30c32
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1062t⟩
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  decide +kernel
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 24387144957
noncomputable def c1063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc320f0c0c100c00cc0c0403d
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1063t⟩
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  decide +kernel
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 24387145097
noncomputable def c1064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc03d00c00fc0304c32
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1064t⟩
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  decide +kernel
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 24454344817
noncomputable def c1065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcfc303fc3c330c8c0ecf0c0fd00f703dc304030c0c00c133070fd
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1065t⟩
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  decide +kernel
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 24486344817
noncomputable def c1066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c0ff30c8c3ef0f80fd33f40c100c3c3000f7cfd
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1066t⟩
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  decide +kernel
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 24534344817
noncomputable def c1067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0f38ff203383c33cc833d30c80c100c033000f4cf2
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1067t⟩
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  decide +kernel
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 24707144817
noncomputable def c1068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff33c8ff20f0c33d30c80c100c033000f4f32
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1068t⟩
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  decide +kernel
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 24806344817
noncomputable def c1069tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f403c1000f40f01000c0f030fc0c000c1
noncomputable def c1069tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff03e00f0c303e3c3f7f0fd0c0c8f03e
noncomputable def c1069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1069tl c1069tr
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1069t⟩
theorem c1069tl_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tl.values = true := by
  decide +kernel
theorem c1069tr_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tr.values = true := by
  decide +kernel
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1069tl c1069tr (by decide +kernel) c1069tl_closed c1069tr_closed
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 25027144837
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3fcc3f3cfcfff300f40c1c304ccc00c300cf330c32
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 25027144857
noncomputable def c1071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3fcc3f3cfcfff3c0f70c100f7ccc00c0ccc0304c32
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1071t⟩
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  decide +kernel
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 25027144937
noncomputable def c1072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff3fc8f3233c83f30cf40c100f4ccc00c030c3f30c32
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1072t⟩
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  decide +kernel
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 25027145097
noncomputable def c1073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff0fcc03d30c8ffc00c0cfc0307c3f
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1073t⟩
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  decide +kernel
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 25094344817
noncomputable def c1074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf30403dc0f70c100c30300304cc1
noncomputable def c1074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffff303ff3f330cbc0e0fccff3
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1074t⟩
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tl.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tr.values = true := by
  decide +kernel
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 25126344817
noncomputable def c1075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc32f0f83f300f4cfd00c3c300307cfd
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1075t⟩
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  decide +kernel
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 25353544817
noncomputable def c1076t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8001da9c04480ed82e000003b564c0448000382000876ad23489800079b54c260001c78000356320184dc00008040000003201710800008040000000180000076ac60084200002019b880000804002000048d
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1da76ac0038000), (unpackWindows 9 3 5 0x2613226109b8044cdc4710842100020000), c1076t⟩
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076t.values = true := by
  decide +kernel
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 25356744817
noncomputable def c1077tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc1c03043ff0c3fc0cff0cffc033f0ccfc303f0000c003f030fc00ff0
noncomputable def c1077tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x32c00cb0ffd30ff40ffd33ff4003d00ff43fc1c3f04cfc1cff0703fd
noncomputable def c1077tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1077tll c1077tlr
noncomputable def c1077trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ceccf3b03cecc33803ce30f3b00ce30338c00e0003b000e0033830ce
noncomputable def c1077trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff00ff00fcf03f330fcc00f3c03cc3fcec3f38cfcecff38c0f3
noncomputable def c1077tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c1077trl c1077trr
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x330ccc00), c1077t⟩
theorem c1077tll_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tll.values = true := by
  decide +kernel
theorem c1077tlr_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tlr.values = true := by
  decide +kernel
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1077tll c1077tlr (by decide +kernel) c1077tll_closed c1077tlr_closed
theorem c1077trl_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077trl.values = true := by
  decide +kernel
theorem c1077trr_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077trr.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c1077trl c1077trr (by decide +kernel) c1077trl_closed c1077trr_closed
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 25385544817
noncomputable def c1078t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8001da9c04480ed8ae000003b564c0448000382000876ad23489880079b54c660001e7800035632018cde00008040000003201790800008040000000180000076ac60084200002019bc80000804002000048d
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1da76ac0038000), (unpackWindows 9 3 5 0x2633226319bc044cde4790842100020000), c1078t⟩
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078t.values = true := by
  decide +kernel
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 25388744817
noncomputable def c1079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f83fd30cbc320f0403d00c03f003040fd
noncomputable def c1079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcc0fff3f8ffefff8cff
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1079t⟩
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tl.values = true := by
  decide +kernel
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tr.values = true := by
  decide +kernel
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 25391944817
noncomputable def c1080tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fe0fff80ffd0c0c830fe03f04003d000c00ff00030403fd
noncomputable def c1080tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff3fffc33ff3cffc0fff0c3fcf0ff03fccf03f003fc03ff
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1080t⟩
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tl.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tr.values = true := by
  decide +kernel
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part105
