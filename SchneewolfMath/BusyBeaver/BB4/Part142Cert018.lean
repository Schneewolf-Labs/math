import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c1058M : Machine 4 := unpackMachine4 726307497
noncomputable def c1058tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8aee01ce7a12db80739e800133d39b5009a8f4ecc4026b3d3b312b9b80039e80012e192a71358cf4e58c00120192a700004f4e180000000006022b480001804d6200016300004f4eca4
noncomputable def c1058tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b158003d254d7201cf5740000003201066f39ce7a2b9bce739e80001a70c806b9b8e739e88aef39ce7a12db8e739e8ae6e01ce7a22bb8e739e8066e39ce7a12dbce739e8
noncomputable def c1058tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 110461663720) c1058tll c1058tlr
noncomputable def c1058trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x26a39e9d980004e7a7664d6339e9cb800038643824d6201e9cb8004ce7a7364d7339cf574096ce73d5d003339cf57535c8e73d5d025a39cf57400c8e73d5dac5739cf5740000064382
noncomputable def c1058trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcce7abbb4d7339eaeeeb15ce7abbb003239eaeed35c8e7abbb025b39eaeed35c807abbbac5639eaeec09a8003893ac56000120c0000c87483026ba70e24c0968e7abbb
noncomputable def c1058tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41555568486) c1058trl c1058trr
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2960724016477) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9cf439e803d4e731ce601ce7a7386400c9a70c0018000), (unpackWindows 8 3 5 0x4d72006409aa6b1025b58ac0048000), c1058t⟩
theorem c1058tll_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tll.values = true := by
  decide +kernel
theorem c1058tlr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tlr.values = true := by
  decide +kernel
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 110461663720) c1058tll c1058tlr (by decide +kernel) c1058tll_closed c1058tlr_closed
theorem c1058trl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trl.values = true := by
  decide +kernel
theorem c1058trr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trr.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41555568486) c1058trl c1058trr (by decide +kernel) c1058trl_closed c1058trr_closed
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2960724016477) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 729507497
noncomputable def c1059tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2663b32cf40998ed5b450000cb32c9400000032019bd6000ec9400056ccb254ce3665aac0004d99699c4ce201daac1337800058c00000000601eb4800018000120192671338dab6ab0
noncomputable def c1059tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x99b2cc8db02675b3236c09980037930000321d20c00032c748302663b3236c004d99664e00136ad9938000599638202675b56d1400000643824cde01d98ba6f58000483
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41258146629) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb56d665803b56d565aa3b56b6632cc1d9801900018000), (unpackWindows 5 3 5 0x1334cdf37ac0048000), c1059t⟩
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tl.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tr.values = true := by
  decide +kernel
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41258146629) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 732707497
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x262cc4ed540988ed3b5502633b4ed5400000032014c6b66626c131ae1989b08bd6000ec9531ada769b00013866227131a80769b00012019227000000001807ad20000601317800058c0013666227131ae2769b0
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x262cc32b8c0988eccae302633b32b8c00033074838bd6000120c0000c874830262000de4c004e27664602623b330f8004da766460000cc33098000599838200018660e080004eccc264c5e01d98b8004d998646
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x30cc5998c4ed69d803b33139da63b4d9864ecc1d9801900018000), (unpackWindows 5 3 5 0x1314c5f17ac0048000), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 745507497
noncomputable def c1061t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cff0333c3ccf33e00cc8333efccf8f0cd3c307f0c10ccf00030fc0c3f03c00307f0cd
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1061t⟩
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061t.values = true := by
  decide +kernel
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 751907497
noncomputable def c1062t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf33c3cff0f3fccf8333e3ccfbf033fc33400c13c337f03c000c3f0300ccf00332
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1062t⟩
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062t.values = true := by
  decide +kernel
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 761507497
noncomputable def c1063tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf334fccd3c337f0cd03337f33c00307f03c000c3f0300ccf00cc1
noncomputable def c1063tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf3ff3ccf0f3fc3cc0cf33ccfbf33e00cc8033e0ccfbf033
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1063t⟩
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tl.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tr.values = true := by
  decide +kernel
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 4547115497
noncomputable def c1064tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc8c0f23c337f0cdf00c8f0fcfc3f3f03c000c3f0300ccf000c1
noncomputable def c1064tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30ffcc3ff3f3fc03c330f033cc33f3fc0ccf0f3fc3ccf3f3
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1064t⟩
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tl.values = true := by
  decide +kernel
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tr.values = true := by
  decide +kernel
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 8387115497
noncomputable def c1065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccd0304ccdf3f0f3cfcf3ffc30f3ff000f3f3000c3c30f3c3c3c
noncomputable def c1065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf0c3fff3f03cf0f03ccf33fcccc33ff34332f0cfcf3
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1065t⟩
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tl.values = true := by
  decide +kernel
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tr.values = true := by
  decide +kernel
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 9667115497
noncomputable def c1066tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1066tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc34c0df034f0d00040c1fcf3cfcfff000d
noncomputable def c1066tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1066tll c1066tlr
noncomputable def c1066trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333fccc33200cfc333f37fcd3337ccd0f34032
noncomputable def c1066trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf303fc0ff3cfff3003c30f
noncomputable def c1066tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1066trl c1066trr
noncomputable def c1066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1066tl c1066tr
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1066t⟩
theorem c1066tll_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tll.values = true := by
  decide +kernel
theorem c1066tlr_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tlr.values = true := by
  decide +kernel
theorem c1066tl_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1066tll c1066tlr (by decide +kernel) c1066tll_closed c1066tlr_closed
theorem c1066trl_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066trl.values = true := by
  decide +kernel
theorem c1066trr_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066trr.values = true := by
  decide +kernel
theorem c1066tr_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1066trl c1066trr (by decide +kernel) c1066trl_closed c1066trr_closed
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1066tl c1066tr (by decide +kernel) c1066tl_closed c1066tr_closed
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 21187115497
noncomputable def c1067tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f00f000c3c30fcc3cf0
noncomputable def c1067tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf07ffc0307cfcfcf00fc33f0ffc
noncomputable def c1067tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1067tll c1067tlr
noncomputable def c1067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fc33f30ffc3f3cffcf3fccc0f30ccbccd3f37fcdf0cfff3
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1067t⟩
theorem c1067tll_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tll.values = true := by
  decide +kernel
theorem c1067tlr_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tlr.values = true := by
  decide +kernel
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1067tll c1067tlr (by decide +kernel) c1067tll_closed c1067tlr_closed
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tr.values = true := by
  decide +kernel
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 22467115497
noncomputable def c1068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33340c10337cfc3cf3f3cfff0c3c3fc3ff033c0030f0c3f30f3c3c3c
noncomputable def c1068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fc33fffcfc3f3cfc0f30ccff330cc83cd3f37fcdf0cfcf3
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1068t⟩
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tl.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tr.values = true := by
  decide +kernel
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 707131497
noncomputable def c1069t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f3033cff0fd00ccbf0330ccf000c1000c3f030fc0f0f0fd
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1069t⟩
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069t.values = true := by
  decide +kernel
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 716739497
noncomputable def c1070tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f400c1fc0f4333c000c3f030fc0f3f001
noncomputable def c1070tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ccf0f3fc3cff00ef00c803323c03bf033
noncomputable def c1070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1070tl c1070tr
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1070t⟩
theorem c1070tl_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070tl.values = true := by
  decide +kernel
theorem c1070tr_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070tr.values = true := by
  decide +kernel
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1070tl c1070tr (by decide +kernel) c1070tl_closed c1070tr_closed
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 719939497
noncomputable def c1071tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f7c0fd00307303dfc0f4333c3c007f030000c33030fc0f3f001
noncomputable def c1071tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f3033ccc033f00cff033cc038f00efc3f403320c03bf00e
noncomputable def c1071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1071tl c1071tr
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1071t⟩
theorem c1071tl_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tl.values = true := by
  decide +kernel
theorem c1071tr_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tr.values = true := by
  decide +kernel
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1071tl c1071tr (by decide +kernel) c1071tl_closed c1071tr_closed
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 726339497
noncomputable def c1072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3df307c3dfc07f3cf0040c1f0f003c30f3f3000c3c30f3c0f3c
noncomputable def c1072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfcf33cccc33f0cff333c38c0ef03bffdf3f4ffd0ccbf0e
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1072t⟩
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tl.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tr.values = true := by
  decide +kernel
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 729539497
noncomputable def c1073tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3c3c3cf3cf000c3c30fcc0c3c
noncomputable def c1073tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f7cc100f7f013007c013c040c1
noncomputable def c1073tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c1073tll c1073tlr
noncomputable def c1073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cff3303cff0ef038f0ef0cc00e00c83323ff7f3d33f7cfdfff4c0e
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1073t⟩
theorem c1073tll_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tll.values = true := by
  decide +kernel
theorem c1073tlr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tlr.values = true := by
  decide +kernel
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c1073tll c1073tlr (by decide +kernel) c1073tll_closed c1073tlr_closed
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tr.values = true := by
  decide +kernel
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 732739497
noncomputable def c1074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f7f3d0307c01fc07cc13cf0c3cf0f3f3000c3c30f3c3f3c
noncomputable def c1074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfcf3f0ccf0efc3bf333038332003bffdf3f4ffd00cbc0e
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1074t⟩
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tl.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tr.values = true := by
  decide +kernel
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 742339497
noncomputable def c1075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc1f0f7f01fcf3c010304c3cf0f3f3000c3c30f3c0f3c
noncomputable def c1075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f3cfc333cfbf3efccc33230f8ffd33f7cfdfff7c3e
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1075t⟩
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tl.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tr.values = true := by
  decide +kernel
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 745539497
noncomputable def c1076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc1f0f7f01fcf3c010304c3cf0f3f3000c3c30f3c0f3c
noncomputable def c1076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f3cfc333cfbf3efccc33230f8ffd33f7cfdfff7c3e
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1076t⟩
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tl.values = true := by
  decide +kernel
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tr.values = true := by
  decide +kernel
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 751939497
noncomputable def c1077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc1f0f7f01fcf3c010304c3cf0f3f3000c3c30f3c0f3c
noncomputable def c1077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f3cfc333cfbf3efccc33230f8ffd33f7cfdfff7c3e
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1077t⟩
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tl.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tr.values = true := by
  decide +kernel
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 761539497
noncomputable def c1078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3d30f7c3d0307c01fc07cc13cf0c3cf0f3f3000c3c30f3c3f3c
noncomputable def c1078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfcf3f0ccf3efcfbf3330fbffd0ccbcfd03f4cfd3ff7c3e
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1078t⟩
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tl.values = true := by
  decide +kernel
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tr.values = true := by
  decide +kernel
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 716747497
noncomputable def c1079t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3cc0cf3fc0cc0332fc038f0f3fc3f400c13c3f7f03c000c3f0300ccf3c032
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1079t⟩
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079t.values = true := by
  decide +kernel
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 719947497
noncomputable def c1080tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd00304c0fdf03f7f03c000c33030fc0c0333c
noncomputable def c1080tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cff0333c3ccc03300ccb300efc03bc033
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1080t⟩
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tl.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tr.values = true := by
  decide +kernel
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 726347497
noncomputable def c1081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4f3cfcf00c1f3c0c3c00c3c30fcc3c3c
noncomputable def c1081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfc33fccc0f3f03bf0e3ff7ffd0ccbcce
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1081t⟩
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tl.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tr.values = true := by
  decide +kernel
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 732747497
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f4ffdfcf00c133f4c3cf0f3f3000c3c30f3c0f3c
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfcf3f33bc33fccfc0e3c3800e00c8332303bf0e
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 742347497
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4f3cfcf00c1f3c0c3c00c3c30fcc3c3c
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfc33fccc0f3f0fbf3e3ff7ffd0ccbcfe
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 745547497
noncomputable def c1084t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cc0cf3fc0f803323c0fbf0333c3f7f00100307f03c000c3f0300ccf3f0fd
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1084t⟩
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084t.values = true := by
  decide +kernel
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 751947497
noncomputable def c1085t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3cc0cf300ccbf03efc0cc00c13c3f7f03c000c3f0300ccf3f0fd
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1085t⟩
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085t.values = true := by
  decide +kernel
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 761547497
noncomputable def c1086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4f3cfcf00c1f3c0c3c00c3c30fcc3c3c
noncomputable def c1086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfc33fccc0f3f0fbf3e3ff7ffd0ccbcfe
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1086t⟩
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tl.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tr.values = true := by
  decide +kernel
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 4547155497
noncomputable def c1087t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cff00f3c3cc0332fc0cff0f3fc3f400c13c3f7f03c000c3f0300ccf3c032
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1087t⟩
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 2) c1087t.values = true := by
  decide +kernel
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 1987171497
noncomputable def c1088tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cff3f3fc0cff0c3fcf0ff333fc0ccf3c03cfc0f3f030000c0f030300f003fc
noncomputable def c1088tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33c30cf3c3cc0cf3cc33c0332cc0ccf0fd0c3f730fdfc3f7f033
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1088t⟩
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088tl.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088tr.values = true := by
  decide +kernel
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 3267171497
noncomputable def c1089tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f0f3c3fc3ff030f0cf0f3c3f3000c3c3003c03f0
noncomputable def c1089tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf703dc3043c1cf07001cc04ffcf3f03fcfff00c1
noncomputable def c1089tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1089tll c1089tlr
noncomputable def c1089trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc8f32fff4c32f0c83fdcff4cfdccf70fdf3f4ffd
noncomputable def c1089trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf033cccff33fff3f03c0f3f0cff33f3cff0f
noncomputable def c1089tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1089trl c1089trr
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1089t⟩
theorem c1089tll_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tll.values = true := by
  decide +kernel
theorem c1089tlr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tlr.values = true := by
  decide +kernel
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1089tll c1089tlr (by decide +kernel) c1089tll_closed c1089tlr_closed
theorem c1089trl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089trl.values = true := by
  decide +kernel
theorem c1089trr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089trr.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1089trl c1089trr (by decide +kernel) c1089trl_closed c1089trr_closed
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 8387171497
noncomputable def c1090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f7ffc03043fcfcf3cfc3ff033c30f3c3cf3c0030f0c3f30ffc0f3c
noncomputable def c1090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3ff0fffcfc0f333fcf303cccf3f0ccffdfff4332fcccff3
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1090t⟩
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tl.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tr.values = true := by
  decide +kernel
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 9667171497
noncomputable def c1091tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c1091tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f43c100f4c3d3ff3ffc33f3cfc0ff00c1
noncomputable def c1091tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1091tll c1091tlr
noncomputable def c1091trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc332f0cff33f3f4ffd3cf7f3d33f7ffd
noncomputable def c1091trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0fffccc0ff03ff0f
noncomputable def c1091tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1091trl c1091trr
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1091t⟩
theorem c1091tll_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tll.values = true := by
  decide +kernel
theorem c1091tlr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tlr.values = true := by
  decide +kernel
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1091tll c1091tlr (by decide +kernel) c1091tll_closed c1091tlr_closed
theorem c1091trl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091trl.values = true := by
  decide +kernel
theorem c1091trr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091trr.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1091trl c1091trr (by decide +kernel) c1091trl_closed c1091trr_closed
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 12227171497
noncomputable def c1092tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f03f0ffc0c3c3cc3f3000c0c30f0c3cf0
noncomputable def c1092tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03043c103f4ffcfcf3cfc0ff3ffc
noncomputable def c1092tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1092tll c1092tlr
noncomputable def c1092trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3fccc0f3f3cc0333ff7ffd0ccbc33
noncomputable def c1092trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0f303fc0f0c3ff0f
noncomputable def c1092tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1092trl c1092trr
noncomputable def c1092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1092tl c1092tr
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1092t⟩
theorem c1092tll_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tll.values = true := by
  decide +kernel
theorem c1092tlr_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tlr.values = true := by
  decide +kernel
theorem c1092tl_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1092tll c1092tlr (by decide +kernel) c1092tll_closed c1092tlr_closed
theorem c1092trl_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092trl.values = true := by
  decide +kernel
theorem c1092trr_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092trr.values = true := by
  decide +kernel
theorem c1092tr_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1092trl c1092trr (by decide +kernel) c1092trl_closed c1092trr_closed
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1092tl c1092tr (by decide +kernel) c1092tl_closed c1092tr_closed
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 14787171497
noncomputable def c1093tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdfff00c10ff3f3cf3f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1093tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffc3ffcffcfff3cff3303cc3323ff7ffdf0cfff3
noncomputable def c1093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1093tl c1093tr
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1093t⟩
theorem c1093tl_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tl.values = true := by
  decide +kernel
theorem c1093tr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tr.values = true := by
  decide +kernel
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1093tl c1093tr (by decide +kernel) c1093tl_closed c1093tr_closed
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 18627171497
noncomputable def c1094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdfff00c10ff3f3cf3f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffc3ffcffcfff3cff3303cc3323ff7ffdf0cfff3
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1094t⟩
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tl.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tr.values = true := by
  decide +kernel
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 21187171497
noncomputable def c1095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc13ff3ffcf3f3f3c33f03fcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcffff3f0fccff03cfc33fccfffdf3f4ffd0ccbcf3
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1095t⟩
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tl.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tr.values = true := by
  decide +kernel
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 22467171497
noncomputable def c1096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf07ffc03043fcfcf3cfc3ff3c3cffc0c3cf3c0030f0c3f300fc0f3c
noncomputable def c1096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3fffcfc3f33fc0f3f0cff33fff7cfd0ff4ffd0ccbcf3
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1096t⟩
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tl.values = true := by
  decide +kernel
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tr.values = true := by
  decide +kernel
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 25027171497
noncomputable def c1097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f7ffc03043fc33f3cfc3ff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c1097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fff3ff3fc3f303cfcf3f0ccffdfff4332fccfff3
noncomputable def c1097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1097tl c1097tr
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1097t⟩
theorem c1097tl_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tl.values = true := by
  decide +kernel
theorem c1097tr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tr.values = true := by
  decide +kernel
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1097tl c1097tr (by decide +kernel) c1097tl_closed c1097tr_closed
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 8387179497
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf04cfdfff3f3cf3f00c1f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0ff3cfff3fc3fc33fccfffd0ff4ffd0cc80f3
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 9667179497
noncomputable def c1099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf4c3df0f40c1f3f3ffc0f04f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c1099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33fff303cfcf3f03fc33fff43320ff40fd33f7cfd3ff7f33
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1099t⟩
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tl.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tr.values = true := by
  decide +kernel
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 12227179497
noncomputable def c1100tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f3cf0ffc0f3000c0c30f0c3f30
noncomputable def c1100tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c103f7ffc3cf3f3cf3f00c1
noncomputable def c1100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1100tll c1100tlr
noncomputable def c1100trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33fccc3320ff4ffdfff4033
noncomputable def c1100trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0fffcc00f303cf0f
noncomputable def c1100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1100trl c1100trr
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1100t⟩
theorem c1100tll_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tll.values = true := by
  decide +kernel
theorem c1100tlr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tlr.values = true := by
  decide +kernel
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1100tll c1100tlr (by decide +kernel) c1100tll_closed c1100tlr_closed
theorem c1100trl_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100trl.values = true := by
  decide +kernel
theorem c1100trr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100trr.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1100trl c1100trr (by decide +kernel) c1100trl_closed c1100trr_closed
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 14787179497
noncomputable def c1101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf04cfdfff3f3cf3f00c1f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcffc33fccfffd0ff4ffd0cc80f3
noncomputable def c1101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1101tl c1101tr
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1101t⟩
theorem c1101tl_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tl.values = true := by
  decide +kernel
theorem c1101tr_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tr.values = true := by
  decide +kernel
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1101tl c1101tr (by decide +kernel) c1101tl_closed c1101tr_closed
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 16067179497
noncomputable def c1102tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbbd6000f294000372dca54ddf3db63900000003201000196e4804004b724b9c4dde3cb6391377800058c00000000601eb4800018000120192e71377b72d8e4
noncomputable def c1102tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbbe339cf754004e5b96ddbbe3b6cf756ef88e73dd5bbe2d9cf755377ce7b6c5bbe201cf7553778e7b6c5026e3cb72f409bcf6dcbd4dded9edb16ef8e5b3dd5
noncomputable def c1102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1337748592301) c1102tll c1102tlr
noncomputable def c1102trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x190e0800037243827c6a39ce7b5f1ab6739ed7c6b39ce7b5f1a80739ed7c6b96ce7b5f1ab72d9e57c6a000e795f1a8f2d9e57c6b3db6795f1aedb39ed
noncomputable def c1102trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ef8b67bab7bbe339eeadeef8e5b9ab7bbe3b6e6adeef88e7bab7026f96e5e4c09bedb97930000321d20c0006487483026e000de4eef88079ab7
noncomputable def c1102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3226996835459) c1102trl c1102trr
noncomputable def c1102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1323013853) c1102tl c1102tr
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x139edb3d8e7bdb7396e403cce736ce639cf6d9e5b300e73db5b968f2d6e4801900018000), (unpackWindows 6 3 5 0x9bddf14ddf77ac0048000), c1102t⟩
theorem c1102tll_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tll.values = true := by
  decide +kernel
theorem c1102tlr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tlr.values = true := by
  decide +kernel
theorem c1102tl_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1337748592301) c1102tll c1102tlr (by decide +kernel) c1102tll_closed c1102tlr_closed
theorem c1102trl_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102trl.values = true := by
  decide +kernel
theorem c1102trr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102trr.values = true := by
  decide +kernel
theorem c1102tr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3226996835459) c1102trl c1102trr (by decide +kernel) c1102trl_closed c1102trr_closed
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1323013853) c1102tl c1102tr (by decide +kernel) c1102tl_closed c1102tr_closed
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 18627179497
noncomputable def c1103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf04cfdfff3f3cf3f00c1f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcffc33fccfffd0ff4ffd0cc80f3
noncomputable def c1103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1103tl c1103tr
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1103t⟩
theorem c1103tl_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tl.values = true := by
  decide +kernel
theorem c1103tr_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tr.values = true := by
  decide +kernel
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1103tl c1103tr (by decide +kernel) c1103tl_closed c1103tr_closed
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 21187179497
noncomputable def c1104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c1fff00c1f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ffcf3ffcff3ffccc332f0ccffdf3f43fdfff40f3
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1104t⟩
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tl.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tr.values = true := by
  decide +kernel
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 22467179497
noncomputable def c1105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf04cfdfff3f3cf3f00c1f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcffc33fccfffd0ff4ffd0cc80f3
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1105t⟩
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tl.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tr.values = true := by
  decide +kernel
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 25027179497
noncomputable def c1106tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c1106tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f43c133f7ffc33f3cfc3ff00c1
noncomputable def c1106tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1106tll c1106tlr
noncomputable def c1106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fff3ff3fc3f303cfcf3f0ccffdfff4332fccfff3
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1106t⟩
theorem c1106tll_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tll.values = true := by
  decide +kernel
theorem c1106tlr_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tlr.values = true := by
  decide +kernel
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1106tll c1106tlr (by decide +kernel) c1106tll_closed c1106tlr_closed
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tr.values = true := by
  decide +kernel
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 716787497
noncomputable def c1107tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc1cccf0f33cfccf3f03c000c3f0300c0f0333c
noncomputable def c1107tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ce30ccbc332c003803323c3f7f0fd000cb0332
noncomputable def c1107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c1107tll c1107tlr
noncomputable def c1107trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f3fc0cc00f3c03cff3ce0cf3b33ce3cf38f033
noncomputable def c1107trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3cf3cf33f3cfccf3033cf0cf3333cc3cf3
noncomputable def c1107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c1107trl c1107trr
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245966) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1107t⟩
theorem c1107tll_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tll.values = true := by
  decide +kernel
theorem c1107tlr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tlr.values = true := by
  decide +kernel
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c1107tll c1107tlr (by decide +kernel) c1107tll_closed c1107tlr_closed
theorem c1107trl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trl.values = true := by
  decide +kernel
theorem c1107trr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trr.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c1107trl c1107trr (by decide +kernel) c1107trl_closed c1107trr_closed
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245966) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 732787497
noncomputable def c1108tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x262cc4ef540988ef3bd502633bcef5400000032014c6b76626c131ae1989b08bd6000ee9531ade779b00013866227131a80779b00012019227000000001807ad20000601317800058c0013766227131ae2779b0
noncomputable def c1108tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x262cc32b8c0988eecae302633bb2b8c00033074838bd6000120c0000c874830262000de4c004e27764602623bb30f8004de776460000cc330980005d9838200018660e080004eecc264c5e01dd8b8004dd98646
noncomputable def c1108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c1108tl c1108tr
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x30cc5d98c4ef79dc03bb3139de63bcd9864eec1dd801900018000), (unpackWindows 5 3 5 0x1314c5f17ac0048000), c1108t⟩
theorem c1108tl_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tl.values = true := by
  decide +kernel
theorem c1108tr_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tr.values = true := by
  decide +kernel
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c1108tl c1108tr (by decide +kernel) c1108tl_closed c1108tr_closed
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 745587497
noncomputable def c1109t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cc0cf3fcff833fe3cffbf033fc3f400c13c3f7f03c000c3f0300ccf00332
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1109t⟩
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109t.values = true := by
  decide +kernel
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 8387195497
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f40c133f7cfc3cf3f3cfff3c3cffc0c3cfcc0030f0c0330f3c033c
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcffc3fff3f03fccff3cc0f333cfc33fff4332fcccff3
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 9667195497
noncomputable def c1111tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1111tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf433d3cf4c3dfff03010307c3d
noncomputable def c1111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1111tll c1111tlr
noncomputable def c1111trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0cff3303cc032f3f4ffdfff4332
noncomputable def c1111trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccff03ff0f033fccf
noncomputable def c1111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1111trl c1111trr
noncomputable def c1111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1111tl c1111tr
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1111t⟩
theorem c1111tll_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tll.values = true := by
  decide +kernel
theorem c1111tlr_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tlr.values = true := by
  decide +kernel
theorem c1111tl_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1111tll c1111tlr (by decide +kernel) c1111tll_closed c1111tlr_closed
theorem c1111trl_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111trl.values = true := by
  decide +kernel
theorem c1111trr_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111trr.values = true := by
  decide +kernel
theorem c1111tr_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1111trl c1111trr (by decide +kernel) c1111trl_closed c1111trr_closed
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1111tl c1111tr (by decide +kernel) c1111tl_closed c1111tr_closed
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 16067195497
noncomputable def c1112t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffff3ff033cff0333c3cc33fffc3f400c13c3f7f03c000c3f0300ccf00332
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1112t⟩
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112t.values = true := by
  decide +kernel
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 21187195497
noncomputable def c1113tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f3cf000c3c30fcc03f0
noncomputable def c1113tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf07ffc03043fcfcf0cfcf3f0ffc
noncomputable def c1113tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1113tll c1113tlr
noncomputable def c1113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fff3ff3ffcf3fccc0f30ccbcfd3ff7ffdf0cfff3
noncomputable def c1113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1113tl c1113tr
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1113t⟩
theorem c1113tll_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tll.values = true := by
  decide +kernel
theorem c1113tlr_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tlr.values = true := by
  decide +kernel
theorem c1113tl_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1113tll c1113tlr (by decide +kernel) c1113tll_closed c1113tlr_closed
theorem c1113tr_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tr.values = true := by
  decide +kernel
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1113tl c1113tr (by decide +kernel) c1113tl_closed c1113tr_closed
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 22467195497
noncomputable def c1114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f40c10f04ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c1114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffff3fffcfc3ff3ffcf3fccc0f30cc83fd3ff7ffdf0cc3f3
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1114t⟩
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tl.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tr.values = true := by
  decide +kernel
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 719867557
noncomputable def c1115t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3033cc030e00cc8000e000cc00c100334303c000c030300ccf00ccd
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1115t⟩
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115t.values = true := by
  decide +kernel
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 751867557
noncomputable def c1116t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3cc0cf300cf80332300fb3033cc33400c10c334f03c000c0f0300ccf00ccd
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1116t⟩
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116t.values = true := by
  decide +kernel
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 710339557
noncomputable def c1117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc040c130f0f3cf0070f00fc333000c303003c33f0
noncomputable def c1117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c380f30cc8c0e0c38c3d3cf4fc1f3043c1ff040fd
noncomputable def c1117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1117tl c1117tr
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1117t⟩
theorem c1117tl_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tl.values = true := by
  decide +kernel
theorem c1117tr_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tr.values = true := by
  decide +kernel
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1117tl c1117tr (by decide +kernel) c1117tl_closed c1117tr_closed
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 726339557
noncomputable def c1118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33038f0e03f4c3d3cf43320307c01fc04c3c00c003c3cf3cc1
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1118t⟩
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  decide +kernel
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 729539557
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf304f01fc040c10004c0100c0c3c3cf3c01
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30038c0e3c3803230f4f3d03f4332
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 732739557
noncomputable def c1120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc0e3c3833203f40320038c3d0307cc1f00403030f0f3cfc04f3d
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1120t⟩
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120t.values = true := by
  decide +kernel
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 758339557
noncomputable def c1121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf307f0103040fc00c0c3c3cf3c01
noncomputable def c1121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3e3cf80fdff04c3d3cf4332
noncomputable def c1121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1121tl c1121tr
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1121t⟩
theorem c1121tl_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tl.values = true := by
  decide +kernel
theorem c1121tr_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tr.values = true := by
  decide +kernel
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1121tl c1121tr (by decide +kernel) c1121tl_closed c1121tr_closed
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 761539557
noncomputable def c1122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80f30cc8f3d03f4c3ef307f010304f3c00c0c3cf004c3d
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1122t⟩
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  decide +kernel
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 764739557
noncomputable def c1123tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307c01fc04cfc00c0c3c3cf0ffc
noncomputable def c1123tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f4f3dff04c3df0f7f3d
noncomputable def c1123tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1123tll c1123tlr
noncomputable def c1123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfffe03cc3fe33fbcfe3ffbf3ef0f8f3e0fc8ffdfff433230f80fe
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1123t⟩
theorem c1123tll_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tll.values = true := by
  decide +kernel
theorem c1123tlr_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tlr.values = true := by
  decide +kernel
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1123tll c1123tlr (by decide +kernel) c1123tll_closed c1123tlr_closed
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tr.values = true := by
  decide +kernel
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 710347557
noncomputable def c1124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c0fc33f030f00f000c3030ccc30f0
noncomputable def c1124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3303830e3c380fd33043c13f04332
noncomputable def c1124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1124tl c1124tr
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1124t⟩
theorem c1124tl_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tl.values = true := by
  decide +kernel
theorem c1124tr_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tr.values = true := by
  decide +kernel
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1124tl c1124tr (by decide +kernel) c1124tl_closed c1124tr_closed
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 719947557
noncomputable def c1125t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f3033cc330e00ccb300e300cc00c1303f7303c000c330300ccf00cfd
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1125t⟩
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125t.values = true := by
  decide +kernel
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 745547557
noncomputable def c1126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80f303f433230fbf010304f3c00c0c3cf007cc1
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1126t⟩
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126t.values = true := by
  decide +kernel
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 751947557
noncomputable def c1127t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cc0cf30ccf80332fc0fbf033fc3f400c13c3f7f03c000c3f0300ccf00cfd
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1127t⟩
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127t.values = true := by
  decide +kernel
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 713539577
noncomputable def c1128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3043013c0400100c0c3c3cf0c01
noncomputable def c1128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30e033833200f433d00c800e
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1128t⟩
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tl.values = true := by
  decide +kernel
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tr.values = true := by
  decide +kernel
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 3279843577
noncomputable def c1129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f0cc80ce03cc3010304f3c00c0c3c0004032
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1129t⟩
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  decide +kernel
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 745451577
noncomputable def c1130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc33e03f8f0d3f04c0d0cc80c130f0f3cc3c0030c0c3330cfc0cc1
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1130t⟩
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  decide +kernel
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 8428643577
noncomputable def c1131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ef3cbff2fccbc320cc80f23ff3f3c33f033c00c0c3c3cf00c1
noncomputable def c1131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333c0f30fcfccf3ffbcfe0ff80fe3cfbf3e33fbffe
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1131t⟩
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tl.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tr.values = true := by
  decide +kernel
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 21228643577
noncomputable def c1132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3e0fcbff2fccbc320ccbcf2fff03fc3ff0f3c00c0c3c33f00c1
noncomputable def c1132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fc0f30fcfcff3ffbcfe0ff80fe3cfbf3e33fbffe
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1132t⟩
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tl.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tr.values = true := by
  decide +kernel
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 2031843577
noncomputable def c1133tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcc3f0f3cf0f333cfcf33f0c0f333000c3030c3c0c3c
noncomputable def c1133tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3cbfc1f304fc10ccbffc03073fcf3f03fc3ff0cc1
noncomputable def c1133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1133tll c1133tlr
noncomputable def c1133trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf333ccffef3f83fefffbf3e03f833e3fcbff23cf8cfe
noncomputable def c1133trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3fc0f3c3fff30fccff3303ff0f
noncomputable def c1133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1133trl c1133trr
noncomputable def c1133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1133tl c1133tr
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1133t⟩
theorem c1133tll_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tll.values = true := by
  decide +kernel
theorem c1133tlr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tlr.values = true := by
  decide +kernel
theorem c1133tl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1133tll c1133tlr (by decide +kernel) c1133tll_closed c1133tlr_closed
theorem c1133trl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133trl.values = true := by
  decide +kernel
theorem c1133trr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133trr.values = true := by
  decide +kernel
theorem c1133tr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1133trl c1133trr (by decide +kernel) c1133trl_closed c1133trr_closed
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1133tl c1133tr (by decide +kernel) c1133tl_closed c1133tr_closed
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 4553443597
noncomputable def c1134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0cf0cc800e0c383010304f3c00c0c3c0004032
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1134t⟩
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  decide +kernel
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 4585443597
noncomputable def c1135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0cf0cc803e0cf8f010304f3c00c0c3c3004cc1
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1135t⟩
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  decide +kernel
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 17353443597
noncomputable def c1136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0ff30383323cc8f0ec3073010304f3c00c0c3cc004c32
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1136t⟩
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  decide +kernel
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 17385443597
noncomputable def c1137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff0cc8c3e3cfbf010304f3c00c0c3cf007cc1
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1137t⟩
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  decide +kernel
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 18627091597
noncomputable def c1138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f34ccdf337ffcfcf3cfc030433c30f3c3cf3c0030f0c3f30ffc0f3c
noncomputable def c1138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcfff03fcf3ffcfccff30ffcf3ffcff330ccbc3303cfc3f
noncomputable def c1138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1138tl c1138tr
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1138t⟩
theorem c1138tl_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tl.values = true := by
  decide +kernel
theorem c1138tr_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tr.values = true := by
  decide +kernel
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1138tl c1138tr (by decide +kernel) c1138tl_closed c1138tr_closed
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 18627099597
noncomputable def c1139tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1139tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0df03430d3c3400dfff00010304c0d
noncomputable def c1139tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1139tll c1139tlr
noncomputable def c1139trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0cff3303cc032f334fcdff34332
noncomputable def c1139trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffff3f30ffc3f3cfc0ff
noncomputable def c1139tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1139trl c1139trr
noncomputable def c1139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1139tl c1139tr
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1139t⟩
theorem c1139tll_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tll.values = true := by
  decide +kernel
theorem c1139tlr_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tlr.values = true := by
  decide +kernel
theorem c1139tl_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1139tll c1139tlr (by decide +kernel) c1139tll_closed c1139tlr_closed
theorem c1139trl_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139trl.values = true := by
  decide +kernel
theorem c1139trr_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139trr.values = true := by
  decide +kernel
theorem c1139tr_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1139trl c1139trr (by decide +kernel) c1139trl_closed c1139trr_closed
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1139tl c1139tr (by decide +kernel) c1139tl_closed c1139tr_closed
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 18627171597
noncomputable def c1140tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1140tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f7ffcf3f03fc3ff00c1
noncomputable def c1140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1140tll c1140tlr
noncomputable def c1140trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3f3ffcc0f30ccbc33fccfcf3
noncomputable def c1140trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c1140tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c1140trl c1140trr
noncomputable def c1140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1140tl c1140tr
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1140t⟩
theorem c1140tll_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tll.values = true := by
  decide +kernel
theorem c1140tlr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tlr.values = true := by
  decide +kernel
theorem c1140tl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1140tll c1140tlr (by decide +kernel) c1140tll_closed c1140tlr_closed
theorem c1140trl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140trl.values = true := by
  decide +kernel
theorem c1140trr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140trr.values = true := by
  decide +kernel
theorem c1140tr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c1140trl c1140trr (by decide +kernel) c1140trl_closed c1140trr_closed
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1140tl c1140tr (by decide +kernel) c1140tl_closed c1140tr_closed
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 18627179597
noncomputable def c1141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff4cfdf3f40c1f3f3ffc0f04f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c1141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffc0ff3cfff3f33fcc3ff3cfff3fccfffd0ccbc3303cfc3f
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1141t⟩
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tl.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tr.values = true := by
  decide +kernel
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 774251217
noncomputable def c1142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc3320c38c0d0f04fc13c340c10fc33f003c0030c0c3330c3c0cc1
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1142t⟩
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  decide +kernel
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 777451217
noncomputable def c1143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380f33c34fc1303433233073f0030733000c3030c3c03c1
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1143t⟩
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  decide +kernel
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 780651237
noncomputable def c1144tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3c10cc3733c1c030433c13cf04c0ccf0333c0f0000c0c0f0c003000c1
noncomputable def c1144tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcb03f2c0cc8c332f0cc8f3cdfcf3433cd3cc37f30dccf340332
noncomputable def c1144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c1144tll c1144tlr
noncomputable def c1144trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33ccccf33fc3bff0e033cfcf0e0fc3b0f0ef0fc80f0e33c3b3f0e
noncomputable def c1144trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3f3fcc3ff3cffcc0ff3c3fccfcf30f3cf3cf3ff3cccff3
noncomputable def c1144tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249075) c1144trl c1144trr
noncomputable def c1144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1144tl c1144tr
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1144t⟩
theorem c1144tll_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144tll.values = true := by
  decide +kernel
theorem c1144tlr_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144tlr.values = true := by
  decide +kernel
theorem c1144tl_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c1144tll c1144tlr (by decide +kernel) c1144tll_closed c1144tlr_closed
theorem c1144trl_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144trl.values = true := by
  decide +kernel
theorem c1144trr_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144trr.values = true := by
  decide +kernel
theorem c1144tr_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249075) c1144trl c1144trr (by decide +kernel) c1144trl_closed c1144trr_closed
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1144tl c1144tr (by decide +kernel) c1144tl_closed c1144tr_closed
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 780651257
noncomputable def c1145tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3000d0cc34f3c10cf0733c1fcf07c0cc00307c0f0000c0c0f03033300c1
noncomputable def c1145tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcb03f2c0cc8c332f0cc8f3cdfcf3433cd3cc37f30dccf340332
noncomputable def c1145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c1145tll c1145tlr
noncomputable def c1145trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33ccccf33fc3bff0e033cfcf0e0fc3b0f0ef0fc80f0e33c3b3f0e
noncomputable def c1145trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3f3fcc3ff3cffcc0ff3c3fccfcf30f3cf3cf3ff3cccff3
noncomputable def c1145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249075) c1145trl c1145trr
noncomputable def c1145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1145tl c1145tr
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1145t⟩
theorem c1145tll_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tll.values = true := by
  decide +kernel
theorem c1145tlr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tlr.values = true := by
  decide +kernel
theorem c1145tl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c1145tll c1145tlr (by decide +kernel) c1145tll_closed c1145tlr_closed
theorem c1145trl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trl.values = true := by
  decide +kernel
theorem c1145trr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trr.values = true := by
  decide +kernel
theorem c1145tr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249075) c1145trl c1145trr (by decide +kernel) c1145trl_closed c1145trr_closed
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1145tl c1145tr (by decide +kernel) c1145tl_closed c1145tr_closed
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142
