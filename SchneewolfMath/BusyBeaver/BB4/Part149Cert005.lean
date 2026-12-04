import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part149
noncomputable def c870M : Machine 4 := unpackMachine4 1035988637
noncomputable def c870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce30cc03200380ce03f00f100c3c3030f0cfd
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c870t⟩
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  decide +kernel
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 1163988637
noncomputable def c871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc00e03383ce03c4cfd00c3c3030f0032
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c871t⟩
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  decide +kernel
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 76788637
noncomputable def c872tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0f03c0c3f330fcfc0c0003c000c030303c0c0303c
noncomputable def c872tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x320c3f730fd3c3f400fd30ff000f1c03c700fd
noncomputable def c872tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197628) c872tll c872tlr
noncomputable def c872trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303cec0338c0ce00f3b000ec0fc8c3f20003800ce
noncomputable def c872trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc3c3f0ccfc30ff0f00c30cf3b33ce0030c0fc3
noncomputable def c872tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c872trl c872trr
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c872t⟩
theorem c872tll_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tll.values = true := by
  decide +kernel
theorem c872tlr_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tlr.values = true := by
  decide +kernel
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197628) c872tll c872tlr (by decide +kernel) c872tll_closed c872tlr_closed
theorem c872trl_closed : every (GhostNGram.checkLocal c872M c872S 2) c872trl.values = true := by
  decide +kernel
theorem c872trr_closed : every (GhostNGram.checkLocal c872M c872S 2) c872trr.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c872trl c872trr (by decide +kernel) c872trl_closed c872trr_closed
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 2) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 140788637
noncomputable def c873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c3ce030c00e03c83f203383fd03f4cfd03c4030f0c0c3c00f4032
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c873t⟩
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  decide +kernel
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 204788637
noncomputable def c874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c00e03383ce03c4cfd00c3c3030f0032
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c874t⟩
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  decide +kernel
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 396788637
noncomputable def c875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4c3c3cf00f1fcc3cf000c3c300cc3ff0
noncomputable def c875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0ce0f380c30fc800e00c833203c830e
noncomputable def c875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c875tl c875tr
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c875t⟩
theorem c875tl_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tl.values = true := by
  decide +kernel
theorem c875tr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tr.values = true := by
  decide +kernel
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c875tl c875tr (by decide +kernel) c875tl_closed c875tr_closed
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 460788637
noncomputable def c876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c3ce030c00e00c83f20338cfd0cc40f13fc0030f0c0cf030f03fd
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c876t⟩
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  decide +kernel
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 524788637
noncomputable def c877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4f3c03c4cfdf3c3ff000c3c30fcc0c3c
noncomputable def c877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303383ce030c00e0cc80f20fc830e
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c877t⟩
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tl.values = true := by
  decide +kernel
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tr.values = true := by
  decide +kernel
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 588788637
noncomputable def c878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffd00c8f3c03c4cfdf3c3ff000c3c30fcc0c3c
noncomputable def c878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0030c0c0c30c380ce03c83f200383ce
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c878t⟩
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tl.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tr.values = true := by
  decide +kernel
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 716788637
noncomputable def c879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc00e03383ce03c4cfd00c3c3030f0032
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c879t⟩
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  decide +kernel
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 780788637
noncomputable def c880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce03cc03200380ce03c4c3d00c3c3030f0cfd
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c880t⟩
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  decide +kernel
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 844788637
noncomputable def c881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe303bcfd00cb03203c70f100c3c3030f0cfd
noncomputable def c881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf3cf38fce033b0ce0f3bfce
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c881t⟩
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tl.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tr.values = true := by
  decide +kernel
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 1036788637
noncomputable def c882tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fcfc3f3c3f00c0f3f03c00fc303f0000c0f030fc0c0c3f0
noncomputable def c882tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff1cffc70ff133fc7cff1003c700f1ccff0f3fcfcff00ff1
noncomputable def c882tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c882tll c882tlr
noncomputable def c882trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300ce30338000ec003800ce3c3f7f0fdfffc430fdcc3f40032
noncomputable def c882trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03ccf3cefcf3800f3f0f3833ce00f3b03ce30f3b33ce
noncomputable def c882tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245966) c882trl c882trr
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c882t⟩
theorem c882tll_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tll.values = true := by
  decide +kernel
theorem c882tlr_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tlr.values = true := by
  decide +kernel
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c882tll c882tlr (by decide +kernel) c882tll_closed c882tlr_closed
theorem c882trl_closed : every (GhostNGram.checkLocal c882M c882S 2) c882trl.values = true := by
  decide +kernel
theorem c882trr_closed : every (GhostNGram.checkLocal c882M c882S 2) c882trr.values = true := by
  decide +kernel
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245966) c882trl c882trr (by decide +kernel) c882trl_closed c882trr_closed
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 2) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 1100788637
noncomputable def c883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1c3c43f1cfc4cfcf3f0c3c00c3c30f0f00f1
noncomputable def c883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cf3ce3f3bfce033b0cef3f403200383ce
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c883t⟩
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tl.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tr.values = true := by
  decide +kernel
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 1164788637
noncomputable def c884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f300380ce0f38cfd00c8c3c00c3c3003c43f2
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c884t⟩
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  decide +kernel
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 1228788637
noncomputable def c885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc00e03383ce03c4cfd00c3c3030f0032
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c885t⟩
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  decide +kernel
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 1293428637
noncomputable def c886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c0ce33f43c20f38c3c03c7c3000c0c3000f00fd
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c886t⟩
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  decide +kernel
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 1294228637
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f00f3c0c0f03ff0000f00c3c3fcc0fc300fcc0f030000c030300f0c033f0
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf0333c0fc203c0803c200f380ffd000080cfd003f430fd0f3f40c02
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 2) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 2) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 2) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 1295028637
noncomputable def c888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43f203f70fd33f4c3c03c7c3000c0c3000f30f1
noncomputable def c888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33cfceff3b00ff3383ce3fcbff2333b3ce
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c888t⟩
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tl.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tr.values = true := by
  decide +kernel
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 2574228637
noncomputable def c889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4f3c03c403df3c3ff000c3c30fcc0c3c
noncomputable def c889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3c20f380cf000830233f43fd3ff40c2
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c889t⟩
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tl.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tr.values = true := by
  decide +kernel
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 3916948637
noncomputable def c890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00383ce000c0f100c3c3030f0cfd
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c890t⟩
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  decide +kernel
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 4108948637
noncomputable def c891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00383ce000c0f100c3c3030f0cfd
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c891t⟩
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  decide +kernel
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 4236948637
noncomputable def c892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00383ce000c0f100c3c3030f0cfd
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c892t⟩
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  decide +kernel
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 4428948637
noncomputable def c893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00383ce000c0f100c3c3030f0cfd
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c893t⟩
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  decide +kernel
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 4620948637
noncomputable def c894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e0f3803330c40f100c3c3030f0cfd
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c894t⟩
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  decide +kernel
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 4748948637
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38cfdf3f40f100c3c3030f30f1
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33fc33033c033cf38fceff38c33
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 4876948637
noncomputable def c896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc73f1f3f00f1c3c4c3cf0f00f000c3c30c3c0cfc
noncomputable def c896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33cfceff3803300383ceffc4cfdf3f73ce
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c896t⟩
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tl.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tr.values = true := by
  decide +kernel
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 4940948637
noncomputable def c897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00383ce00cc0f100c3c3030f0cfd
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c897t⟩
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  decide +kernel
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 5068948637
noncomputable def c898t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc00cf000cc00f300fcc30fd00038303c000c0f030003c403ce
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c898t⟩
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 2) c898t.values = true := by
  decide +kernel
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 5196948637
noncomputable def c899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f38003003c0f100c3c3030f0cfd
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c899t⟩
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  decide +kernel
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 5388948637
noncomputable def c900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f38003003c0f100c3c3030f0cfd
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c900t⟩
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  decide +kernel
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 5516948637
noncomputable def c901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f38003003c0f100c3c3030f0cfd
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c901t⟩
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  decide +kernel
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 5708948637
noncomputable def c902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f38003003c0f100c3c3030f0cfd
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c902t⟩
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  decide +kernel
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 5900948637
noncomputable def c903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3ce00cc00f30c40f100c3c3030f0cfd
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c903t⟩
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  decide +kernel
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 6028948637
noncomputable def c904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf38cfdf3f40f100c3c3030f30f1
noncomputable def c904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033cc333f3bfce00cfc33
noncomputable def c904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c904tl c904tr
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c904t⟩
theorem c904tl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tl.values = true := by
  decide +kernel
theorem c904tr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tr.values = true := by
  decide +kernel
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c904tl c904tr (by decide +kernel) c904tl_closed c904tr_closed
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 6156948637
noncomputable def c905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc73f1f3f00f1c3c4c3cf0f00f000c3c30c3c0cfc
noncomputable def c905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33ffce00cc00f0f3b3ceffc4cfdf3f4fce
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c905t⟩
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tl.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tr.values = true := by
  decide +kernel
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 6220948637
noncomputable def c906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f38033003c0f100c3c3030f0cfd
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c906t⟩
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  decide +kernel
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 6348948637
noncomputable def c907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf03cc3f3003ccfd0f38c3c00c3c3003c4033
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c907t⟩
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  decide +kernel
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 7692948637
noncomputable def c908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3ff40f133f43ce30f3cf0ffc033000c3c30fcc0f3c
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c908t⟩
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  decide +kernel
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 8973428637
noncomputable def c909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf130f00310cc4cf000c0c30f0c0ff0
noncomputable def c909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0ce33f43fd0f083ce
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c909t⟩
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tl.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tr.values = true := by
  decide +kernel
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 8974228637
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7ff030f0f3c33c3cf000c3c30fcc0ff0
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0f083ce033c00233f43fd3ff4302
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 8975028637
noncomputable def c911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3103c4c3c30c4331f3c0ff000c3c3033c3ff0
noncomputable def c911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00f033f0cf33383ce0ff4ffd0fc8fce
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c911t⟩
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tl.values = true := by
  decide +kernel
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tr.values = true := by
  decide +kernel
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 10254228637
noncomputable def c912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0f380cf0008cfd3ff43023cf3ff030f3f3000c3c30f3c00f1
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c912t⟩
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  decide +kernel
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 11596948637
noncomputable def c913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f13fc4cfcf3f00f1c3c0c3c00c3c3003c3c3c
noncomputable def c913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cf03fc0c0cf3f3bfce33f7cfd0f38303
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c913t⟩
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tl.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tr.values = true := by
  decide +kernel
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 11660948637
noncomputable def c914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3ce0c0c0f100c3c3030f0cfd
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c914t⟩
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  decide +kernel
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 11788948637
noncomputable def c915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c0030c0c0c303c4cfd00c3c3030f03ce
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c915t⟩
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  decide +kernel
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 11916948637
noncomputable def c916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f38cfd3ff43033cf3ff030f3f3000c3c30f3c00f1
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c916t⟩
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  decide +kernel
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 12108948637
noncomputable def c917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0c0c0cf0f38cfd3ff40033cf3ff030f3f3000c3c30f3c00f1
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c917t⟩
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  decide +kernel
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 12300948637
noncomputable def c918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4cf1f3c7c3c00c3c3030f00f1
noncomputable def c918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33ff33033c3330f38fceff38f33
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c918t⟩
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tl.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tr.values = true := by
  decide +kernel
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 12428948637
noncomputable def c919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cc3ce3f3bfce03c4cfd00c3c3030f3cfd
noncomputable def c919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cc0ff03c0cf33cfcf30cccf33fccc00f
noncomputable def c919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c919tl c919tr
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c919t⟩
theorem c919tl_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tl.values = true := by
  decide +kernel
theorem c919tr_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tr.values = true := by
  decide +kernel
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c919tl c919tr (by decide +kernel) c919tl_closed c919tr_closed
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 12556948637
noncomputable def c920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcf3f0ffc03f0f3cfcf0cfc30f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cffccc3333ccc0cf3f3bffd0f3bcfd0fc4cfd3ff7fce
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c920t⟩
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 1) c920tl.values = true := by
  decide +kernel
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 1) c920tr.values = true := by
  decide +kernel
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 12620948637
noncomputable def c921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f38cfd3ff43333cf3ff030f3f3000c3c30f3c00f1
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c921t⟩
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  decide +kernel
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 12748948637
noncomputable def c922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3f3033c3333ff43ce03cc0f130f0f3cf3c0030f0c3f30ffc0cfd
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c922t⟩
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  decide +kernel
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 14092948637
noncomputable def c923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff33f43ce30f0030f0c00f1
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c923t⟩
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  decide +kernel
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 15372948637
noncomputable def c924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fccfd03383ce30c40f100c3c3030f0c3d
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c924t⟩
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  decide +kernel
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 16716948637
noncomputable def c925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300303fcc0e0f3b3ce03c70f100c3c3030f0cfd
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c925t⟩
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  decide +kernel
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 16908948637
noncomputable def c926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c0ff0f3b3ce000f0f133f4c3c00c3c3003c4c0e
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c926t⟩
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  decide +kernel
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 17100948637
noncomputable def c927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0e0f3b00330c40f100c3c3030f0cfd
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c927t⟩
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  decide +kernel
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 17420948637
noncomputable def c928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc0ff30383cecf380f1c3c4c3c00c3c3030c4cfd
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c928t⟩
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  decide +kernel
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 17548948637
noncomputable def c929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3038cfdf3f40f100c3c3030f30f1
noncomputable def c929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc3303ff033cf38fceff38c33
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c929t⟩
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  decide +kernel
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 17740948637
noncomputable def c930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c4cf1f3c7c3c00c3c3030f00f1
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303fcfce30383cecf3bfce
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c930t⟩
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 17996948637
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4c3c00c3030f0c3c3c
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff00cc3f03fcfcef3f43cecf3bfce
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 18188948637
noncomputable def c932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf38cfdf3f40f100c3c3030f30f1
noncomputable def c932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03ff0033f3bfce000fc03
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c932t⟩
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tl.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tr.values = true := by
  decide +kernel
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 18316948637
noncomputable def c933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3bc0330fc0f100c3c3030f0cfd
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c933t⟩
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  decide +kernel
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 18508948637
noncomputable def c934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3bc0330fc0f100c3c3030f0cfd
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c934t⟩
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  decide +kernel
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 18636948637
noncomputable def c935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0ffff3b3ce3f3bc33f3f70f133f4c3c00c3c3003c43ce
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c935t⟩
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  decide +kernel
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 18700948637
noncomputable def c936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3f03fffcecf38fcef0cfcfdc3c4cfdf0c4030f0c0c3c03c43ce
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c936t⟩
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  decide +kernel
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 18828948637
noncomputable def c937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0ffff3b3ce3f3bc33f3f70f133f4c3c00c3c3003c43ce
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c937t⟩
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  decide +kernel
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 18956948637
noncomputable def c938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf3f00f1c3c7c3c00c3c3030f0cfc
noncomputable def c938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fffce0f3b3ce3f3bc33
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c938t⟩
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tl.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tr.values = true := by
  decide +kernel
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 19020948637
noncomputable def c939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3bc3330fc0f100c3c3030f0cfd
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c939t⟩
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  decide +kernel
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 19084948637
noncomputable def c940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc338cfd03380f100c3c3030f30f1
noncomputable def c940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03f30ffc330f3b3ce30cc03f
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c940t⟩
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tl.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tr.values = true := by
  decide +kernel
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 19148948637
noncomputable def c941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ce33f7cfd0f380f100c3c3030f30f1
noncomputable def c941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ffc3fff3bc3330fc0ff
noncomputable def c941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c941tl c941tr
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c941t⟩
theorem c941tl_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tl.values = true := by
  decide +kernel
theorem c941tr_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tr.values = true := by
  decide +kernel
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c941tl c941tr (by decide +kernel) c941tl_closed c941tr_closed
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 20492948637
noncomputable def c942tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1be2c00003e2f8b03cce01be2a0053be2f8a83ccef8be2a0a79800038c99e60000e30f338000180000000006000538000180000a0000e30053806f8a8
noncomputable def c942tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x99e6f8bcf10000000328199e601bcf10002be2f3c429e6f8bcf10f33c5f19bc000a01bcf10f338df19bc3cce000e6f00538df19bc014f17c66f0a79806f3c4
noncomputable def c942tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22414375356) c942tll c942tlr
noncomputable def c942trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1a58580003e29616000b17c5274a79c5f149d99e717c52740028df149d29e637c5274a79800349d000117c4a04002800349d99e6000d2766798df149d
noncomputable def c942trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x99d517c5e9c00645f17a799d437c5e9c0060df17a729d517c5e9e67500037a70018000de9cf33be2954e3cce01a5538053be2954e29d4000de9ca750df17a7
noncomputable def c942tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22414792014) c942trl c942trr
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14619265) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x22f88df17c5e01bc0018000), (unpackWindows 6 3 5 0x267994f33cce029c0028000), c942t⟩
theorem c942tll_closed : every (GhostNGram.checkLocal c942M c942S 2) c942tll.values = true := by
  decide +kernel
theorem c942tlr_closed : every (GhostNGram.checkLocal c942M c942S 2) c942tlr.values = true := by
  decide +kernel
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 2) c942tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22414375356) c942tll c942tlr (by decide +kernel) c942tll_closed c942tlr_closed
theorem c942trl_closed : every (GhostNGram.checkLocal c942M c942S 2) c942trl.values = true := by
  decide +kernel
theorem c942trr_closed : every (GhostNGram.checkLocal c942M c942S 2) c942trr.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 2) c942tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22414792014) c942trl c942trr (by decide +kernel) c942trl_closed c942trr_closed
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 2) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14619265) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 21772948637
noncomputable def c943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7cfc03c7c3c00c3c3030f0cfc
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fffce03fc3ceffc4cfdf3f4fce
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c943t⟩
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tl.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 23054228637
noncomputable def c944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3ce03fc3023ff40020f080f130f0f3cf3c0030f0c3f30ffc0cfd
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c944t⟩
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  decide +kernel
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 24396948637
noncomputable def c945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33f43ce0f0c0fc00c3c3030f00f1
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c945t⟩
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  decide +kernel
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 24588948637
noncomputable def c946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3ce0f0c0f100c3c3030f0cfd
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c946t⟩
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  decide +kernel
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 24716948637
noncomputable def c947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff3ff40f133f43ce30f3cf0ffc033000c3c30fcc0f3c
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c947t⟩
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  decide +kernel
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 24908948637
noncomputable def c948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3c303fc0033ff43ce0c0c0f130f0f3cf3c0030f0c3f30ffc0cfd
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c948t⟩
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  decide +kernel
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 25036948637
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7cfc03c7c3c00c3c3030f0cfc
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffff303fc3f30f38fceff38ff3
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 25100948637
noncomputable def c950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3ce0fcc0f100c3c3030f0cfd
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c950t⟩
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  decide +kernel
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 25228948637
noncomputable def c951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc3f303fccff03c4cfd00c3c3030f03ce
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c951t⟩
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  decide +kernel
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 25356948637
noncomputable def c952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f10ff0ffcfff3c3c33f03f000c3c3030f3cfc
noncomputable def c952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfffff303ff0ffff383f3f3f43ce3f38ff3
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c952t⟩
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tl.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tr.values = true := by
  decide +kernel
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 25420948637
noncomputable def c953tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16717c6af2759c5f1abc9d66000eaf00598df1abc9d6637c6af0b3a800038cacea0000e327538000180000000006000538000180000a0000e300598003abc
noncomputable def c953tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xacea000d2740028df14cd000117c4a04002800349d2cea000d276b3abe2f9c40000000ca04002be2f9c42cea01be712b3a806f9c42ceaf8be7100000df1281
noncomputable def c953tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671545796) c953tll c953tlr
noncomputable def c953trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2cd4000de9eb3500037a79d6601a5558059be295569d66f8a555800000696160000f8a5858b3ac5f14cdacea37c5334002c5f14cdaceb17c53340598069556
noncomputable def c953trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1be2cc0003e2f8b39d6601be2ac059be2f8ab9d66f8be2aeb3545f17a7001917c5e9c0060df17a72cd437c5e9eb350df17a72cd517c5e9c059806f8ab
noncomputable def c953tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1610626983) c953trl c953trr
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771632338125) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x22f88df17c5e01bc0018000), (unpackWindows 6 3 5 0x2b3a96759d6602cc0028000), c953t⟩
theorem c953tll_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tll.values = true := by
  decide +kernel
theorem c953tlr_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tlr.values = true := by
  decide +kernel
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671545796) c953tll c953tlr (by decide +kernel) c953tll_closed c953tlr_closed
theorem c953trl_closed : every (GhostNGram.checkLocal c953M c953S 2) c953trl.values = true := by
  decide +kernel
theorem c953trr_closed : every (GhostNGram.checkLocal c953M c953S 2) c953trr.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1610626983) c953trl c953trr (by decide +kernel) c953trl_closed c953trr_closed
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 2) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771632338125) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 25548948637
noncomputable def c954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f383f303fc0f100c3c3030f0cfd
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c954t⟩
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  decide +kernel
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 19348637
noncomputable def c955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff43ce3cf00f133f7cf0ffc033000c3c30fcc0c3c
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c955t⟩
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  decide +kernel
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 3863188637
noncomputable def c956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf130f00310cc4cf000c0c30f0c0ff0
noncomputable def c956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3ce033c00e33f43fd0f080ce
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c956t⟩
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tl.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tr.values = true := by
  decide +kernel
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 87988637
noncomputable def c957tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f3c03f03fc00f000c3c30fcc0cf0
noncomputable def c957tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4ffcfff0cfcf0f0f3cfcf3cfc
noncomputable def c957tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c957tll c957tlr
noncomputable def c957trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf3f43fd3ff7f3d0fc433d3cf4cfd
noncomputable def c957trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfceff3bcce0f080ce33383ce
noncomputable def c957tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c957trl c957trr
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c957t⟩
theorem c957tll_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tll.values = true := by
  decide +kernel
theorem c957tlr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tlr.values = true := by
  decide +kernel
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c957tll c957tlr (by decide +kernel) c957tll_closed c957tlr_closed
theorem c957trl_closed : every (GhostNGram.checkLocal c957M c957S 1) c957trl.values = true := by
  decide +kernel
theorem c957trr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957trr.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c957trl c957trr (by decide +kernel) c957trl_closed c957trr_closed
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 151988637
noncomputable def c958tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c958tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ffc0cc7cfc3cf3f3c33f0ffc
noncomputable def c958tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c958tll c958tlr
noncomputable def c958trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff4cfd0cf4f3dfcf7cfd
noncomputable def c958trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfceff3bcce0f080ce33383ce
noncomputable def c958tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c958trl c958trr
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c958t⟩
theorem c958tll_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tll.values = true := by
  decide +kernel
theorem c958tlr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tlr.values = true := by
  decide +kernel
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c958tll c958tlr (by decide +kernel) c958tll_closed c958tlr_closed
theorem c958trl_closed : every (GhostNGram.checkLocal c958M c958S 1) c958trl.values = true := by
  decide +kernel
theorem c958trr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958trr.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c958trl c958trr (by decide +kernel) c958trl_closed c958trr_closed
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 215988637
noncomputable def c959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce0c0c0c233f43fd0f08c3c0cc4cf000c3c303fc00f1
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c959t⟩
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  decide +kernel
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 407988637
noncomputable def c960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c3c20f383fd0cc40f133f4ffd
noncomputable def c960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c960tl c960tr
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c960t⟩
theorem c960tl_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tl.values = true := by
  decide +kernel
theorem c960tr_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tr.values = true := by
  decide +kernel
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c960tl c960tr (by decide +kernel) c960tl_closed c960tr_closed
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 471988637
noncomputable def c961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cffd0f083ce03f4cfd00c433103c43fd
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c961t⟩
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tl.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tr.values = true := by
  decide +kernel
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 535988637
noncomputable def c962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3030f083ce000cffd03c4cfd0ff4002
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c962t⟩
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tl.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 599988637
noncomputable def c963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c3ce000cffd03c4cfd0ff43c2
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c963t⟩
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tl.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tr.values = true := by
  decide +kernel
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 727988637
noncomputable def c964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3833333f43fd0f08c3c0cc4cf000c3c303fc00f1
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c964t⟩
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  decide +kernel
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 791988637
noncomputable def c965tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c965tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc40f133c7ffc3cf3f3cf3f0331
noncomputable def c965tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c965tll c965tlr
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccfceff3bcce0338cce0f380c23ff7ffdf3f4f3dfcf4cfd0ff43c2
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c965t⟩
theorem c965tll_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tll.values = true := by
  decide +kernel
theorem c965tlr_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tlr.values = true := by
  decide +kernel
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c965tll c965tlr (by decide +kernel) c965tll_closed c965tlr_closed
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 1047988637
noncomputable def c966tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3c0ff0ffc00f000c3c30fcc0cf0
noncomputable def c966tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ffc0cc7cfc3cf3f3c33f0ffc
noncomputable def c966tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c966tll c966tlr
noncomputable def c966trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff4cfd0cf4f3dfcf7cfd
noncomputable def c966trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccfceff3bcce0f080ce33383ce
noncomputable def c966tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c966trl c966trr
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c966t⟩
theorem c966tll_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tll.values = true := by
  decide +kernel
theorem c966tlr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tlr.values = true := by
  decide +kernel
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c966tll c966tlr (by decide +kernel) c966tll_closed c966tlr_closed
theorem c966trl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966trl.values = true := by
  decide +kernel
theorem c966trr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966trr.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c966trl c966trr (by decide +kernel) c966trl_closed c966trr_closed
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 1111988637
noncomputable def c967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3c20f383fd0cc40f133f4ffd
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c967t⟩
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  decide +kernel
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 1175988637
noncomputable def c968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3c20f38ffd03c4cfd0ff40c2
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c968t⟩
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tl.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tr.values = true := by
  decide +kernel
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 1239988637
noncomputable def c969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f3833303ccffd03c4cfd0ff43c2
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c969t⟩
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tl.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tr.values = true := by
  decide +kernel
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 3864788637
noncomputable def c970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc4c3c30c4331f3c0ff000c3c3033c3ff0
noncomputable def c970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3cecf38ccf0fcb00e33f43fd3ff70ce
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c970t⟩
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tl.values = true := by
  decide +kernel
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tr.values = true := by
  decide +kernel
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 16664788637
noncomputable def c971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4c3d30f0f3c0cc7cf03fc3f3000c3c3033c3ff0
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff3383ceff3bc0efc38ffd33f43fd0fc80ce
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c971t⟩
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tl.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 89588637
noncomputable def c972tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c972tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4ffcfff3cfcfcf00fc33f03fc
noncomputable def c972tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c972tll c972tlr
noncomputable def c972trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff4cfd0cf4f3dfcf7cfd
noncomputable def c972trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfceff3bcce0fc80ce33383ce
noncomputable def c972tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c972trl c972trr
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c972t⟩
theorem c972tll_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tll.values = true := by
  decide +kernel
theorem c972tlr_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tlr.values = true := by
  decide +kernel
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c972tll c972tlr (by decide +kernel) c972tll_closed c972tlr_closed
theorem c972trl_closed : every (GhostNGram.checkLocal c972M c972S 1) c972trl.values = true := by
  decide +kernel
theorem c972trr_closed : every (GhostNGram.checkLocal c972M c972S 1) c972trr.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c972trl c972trr (by decide +kernel) c972trl_closed c972trr_closed
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 153588637
noncomputable def c973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce0f0c3fd03f4cfd0fc8c3c0cc4cf000c3c303fc00f1
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c973t⟩
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  decide +kernel
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 217588637
noncomputable def c974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce0f0c3f233f43fd0338c3c0cc4cf000c3c303fc00f1
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c974t⟩
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  decide +kernel
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 409588637
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3f20f383fd0cc40f133f4ffd
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 473588637
noncomputable def c976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf383c333f43fd0fc8c3c0cc4cf000c3c303fc00f1
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c976t⟩
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  decide +kernel
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 537588637
noncomputable def c977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30fc83ce030cffd03c4cfd0ff4332
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c977t⟩
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  decide +kernel
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 601588637
noncomputable def c978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30f380030c0cffd03c4cfd0ff43f2
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c978t⟩
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tl.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 729588637
noncomputable def c979tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c979tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ffc0cc7cfc3cf3f3c33f0ffc
noncomputable def c979tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c979tll c979tlr
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccfceff3bcce0338cce0f380f23ff7ffdf3f4f3dfcf4cfd0ff43f2
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c979t⟩
theorem c979tll_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tll.values = true := by
  decide +kernel
theorem c979tlr_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tlr.values = true := by
  decide +kernel
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c979tll c979tlr (by decide +kernel) c979tll_closed c979tlr_closed
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 793588637
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce0fccffd33f43fd0fc8c3c0cc4cf000c3c303fc00f1
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 857588637
noncomputable def c981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7ff030f0f3c33c3cf000c3c30fcc0ff0
noncomputable def c981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccce0f38fce3ff40f20cf4cfd0ff43f2
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c981t⟩
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tl.values = true := by
  decide +kernel
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tr.values = true := by
  decide +kernel
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 1049588637
noncomputable def c982tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c0fc0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c982tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ffc0cc7cfc3cf3f3c33f0ffc
noncomputable def c982tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c982tll c982tlr
noncomputable def c982trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff4cfd0cf4f3dfcf7cfd
noncomputable def c982trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfceff3bcce0fc80ce33383ce
noncomputable def c982tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c982trl c982trr
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c982t⟩
theorem c982tll_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tll.values = true := by
  decide +kernel
theorem c982tlr_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tlr.values = true := by
  decide +kernel
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c982tll c982tlr (by decide +kernel) c982tll_closed c982tlr_closed
theorem c982trl_closed : every (GhostNGram.checkLocal c982M c982S 1) c982trl.values = true := by
  decide +kernel
theorem c982trr_closed : every (GhostNGram.checkLocal c982M c982S 1) c982trr.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c982trl c982trr (by decide +kernel) c982trl_closed c982trr_closed
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 1113588637
noncomputable def c983tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c983tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ffc0cc7cfc3cf3f3c33f0ffc
noncomputable def c983tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c983tll c983tlr
noncomputable def c983trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff4cfd0cf4f3dfcf7cfd
noncomputable def c983trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfceff3bcce0fc80ce33383ce
noncomputable def c983tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c983trl c983trr
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c983t⟩
theorem c983tll_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tll.values = true := by
  decide +kernel
theorem c983tlr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tlr.values = true := by
  decide +kernel
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c983tll c983tlr (by decide +kernel) c983tll_closed c983tlr_closed
theorem c983trl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983trl.values = true := by
  decide +kernel
theorem c983trr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983trr.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c983trl c983trr (by decide +kernel) c983trl_closed c983trr_closed
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 1177588637
noncomputable def c984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf383f333f43fd0fc8c3c0cc4cf000c3c303fc00f1
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c984t⟩
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  decide +kernel
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 1241588637
noncomputable def c985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf383f333f43fd0fc8c3c0cc4cf000c3c303fc00f1
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c985t⟩
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  decide +kernel
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 90388637
noncomputable def c986t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30c3f40f0200f3800fc000c0f0300c0f000f1
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c986t⟩
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 2) c986t.values = true := by
  decide +kernel
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 218388637
noncomputable def c987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30f0c3ce00380ce000ccfd0008c3c00c3c3003c4302
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c987t⟩
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  decide +kernel
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 410388637
noncomputable def c988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c30f380c33ff40f133f430230f3cf0ffc033000c3c30fcc0f3c
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c988t⟩
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  decide +kernel
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 538388637
noncomputable def c989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30c083ce030c0f100c3c3030f0cfd
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c989t⟩
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  decide +kernel
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 602388637
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c303030c3ce3ff4302000c0f130f0f3cf3c0030f0c3f30ffc0cfd
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 794388637
noncomputable def c991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f30c080ce0f38c3d33f4c3c00c3c3003c4ffd
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c991t⟩
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  decide +kernel
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 1050388637
noncomputable def c992tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c0fc3ff030f00f000c3c30fcc3cf0
noncomputable def c992tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f10fc4ffcfcf0cfcf3f3ffc
noncomputable def c992tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c992tll c992tlr
noncomputable def c992trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc38c0ef0383023ff7ffd000800e
noncomputable def c992trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cffcefc383ce3f38033
noncomputable def c992tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c992trl c992trr
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c992t⟩
theorem c992tll_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tll.values = true := by
  decide +kernel
theorem c992tlr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tlr.values = true := by
  decide +kernel
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c992tll c992tlr (by decide +kernel) c992tll_closed c992tlr_closed
theorem c992trl_closed : every (GhostNGram.checkLocal c992M c992S 1) c992trl.values = true := by
  decide +kernel
theorem c992trr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992trr.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c992trl c992trr (by decide +kernel) c992trl_closed c992trr_closed
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 1114388637
noncomputable def c993tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c993tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f43f133f7ffc33f3cfc3ff00f1
noncomputable def c993tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c993tll c993tlr
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc33303cffce0f38fce00ccf0ef03830e003bffd0008302303bf0e
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c993t⟩
theorem c993tll_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tll.values = true := by
  decide +kernel
theorem c993tlr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tlr.values = true := by
  decide +kernel
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c993tll c993tlr (by decide +kernel) c993tll_closed c993tlr_closed
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 1242388637
noncomputable def c994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c083ce03cc0f100c3c3030f0cfd
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c994t⟩
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  decide +kernel
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 91188637
noncomputable def c995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf380033ff40f133f430230f3cf0ffc033000c3c30fcc0f3c
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c995t⟩
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  decide +kernel
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 155188637
noncomputable def c996tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c996tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fff00310cc7cfc3cf3f3c33f0ffc
noncomputable def c996tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c996tll c996tlr
noncomputable def c996trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x380020c083c20ff4ffd03f4cfdf3f7ffd
noncomputable def c996trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f3bfce000ff0ef03830e3c383ce
noncomputable def c996tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c996trl c996trr
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c996t⟩
theorem c996tll_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tll.values = true := by
  decide +kernel
theorem c996tlr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tlr.values = true := by
  decide +kernel
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c996tll c996tlr (by decide +kernel) c996tll_closed c996tlr_closed
theorem c996trl_closed : every (GhostNGram.checkLocal c996M c996S 1) c996trl.values = true := by
  decide +kernel
theorem c996trr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996trr.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c996trl c996trr (by decide +kernel) c996trl_closed c996trr_closed
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 219188637
noncomputable def c997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf380030008cfd3ff43023cf3ff030f3f3000c3c30f3c00f1
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c997t⟩
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  decide +kernel
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 411188637
noncomputable def c998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce000cffd03c4cfd0c0bff030f3f3000c3c30f3c0f3c
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c998t⟩
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  decide +kernel
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 475188637
noncomputable def c999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cf3c3ff030f0f3000c0c30f0c3f30
noncomputable def c999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3030f083ce000cffd03c40fd33f4302
noncomputable def c999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c999tl c999tr
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c999t⟩
theorem c999tl_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tl.values = true := by
  decide +kernel
theorem c999tr_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tr.values = true := by
  decide +kernel
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c999tl c999tr (by decide +kernel) c999tl_closed c999tr_closed
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 539188637
noncomputable def c1000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf380030008cfd3ff43023cf3ff030f3f3000c3c30f3c00f1
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1000t⟩
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  decide +kernel
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 603188637
noncomputable def c1001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce000cffd03c4cfd0c0bff030f3f3000c3c30f3c0f3c
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1001t⟩
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  decide +kernel
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 731188637
noncomputable def c1002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc3c20f380330ff4ffd03c40fd33f4302
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1002t⟩
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tl.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tr.values = true := by
  decide +kernel
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 795188637
noncomputable def c1003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330c083ce33f4f3103c4ffd3cf3ff030f3f3000c3c30f3c0c31
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1003t⟩
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  decide +kernel
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 1051188637
noncomputable def c1004tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc7ffc03c7cfcfcf0cfc3ff3c3cffc0c3c03c0030f0c3f30f3c0f3c
noncomputable def c1004tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333f3bfcefc3830e3c383ce3038302003bffdf3f4ffd000bc0e
noncomputable def c1004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1004tl c1004tr
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1004t⟩
theorem c1004tl_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004tl.values = true := by
  decide +kernel
theorem c1004tr_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004tr.values = true := by
  decide +kernel
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1004tl c1004tr (by decide +kernel) c1004tl_closed c1004tr_closed
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 1115188637
noncomputable def c1005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce00ccffd03c4cfd0c0bff030f3f3000c3c30f3c0f3c
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1005t⟩
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  decide +kernel
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 1179188637
noncomputable def c1006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3330f380330c08cfd3ff40c23cf3ff030f3f3000c3c30f3c00f1
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1006t⟩
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  decide +kernel
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 1243188637
noncomputable def c1007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f300cc0f30c08cfd3ff43ce3cf3ff030f3f3000c3c30f3c00f1
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1007t⟩
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  decide +kernel
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 91988637
noncomputable def c1008tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc800f10c3f730fdcc0f0c0fc000c0f0300c0f3c0fc
noncomputable def c1008tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3c3f0f3833c33cf0c03cecfcc8ff32ffcc8c3ce
noncomputable def c1008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c1008tl c1008tr
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1008t⟩
theorem c1008tl_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008tl.values = true := by
  decide +kernel
theorem c1008tr_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008tr.values = true := by
  decide +kernel
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c1008tl c1008tr (by decide +kernel) c1008tl_closed c1008tr_closed
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 219988637
noncomputable def c1009tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccbf33203ccb3332fc0c833323cccbc032cc3f4c032003c400303c0c0303c0c3f4f032
noncomputable def c1009tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3c30cf0cf3c33c30f3003fc00ff0c330f3bc0ce00f3bc00e3fccbff323033bc3ce
noncomputable def c1009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c1009tl c1009tr
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1009t⟩
theorem c1009tl_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tl.values = true := by
  decide +kernel
theorem c1009tr_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tr.values = true := by
  decide +kernel
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c1009tl c1009tr (by decide +kernel) c1009tl_closed c1009tr_closed
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 539988637
noncomputable def c1010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f0f3c03c7cf000c3c30fcc3ff0
noncomputable def c1010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3300cf03330c30e00c833200383ce
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1010t⟩
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tl.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tr.values = true := by
  decide +kernel
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 731988637
noncomputable def c1011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd33f7cfdfff3f3cf3f00f1f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33ccccf3ff383ce3f38c333c3bc0e0c3800e00c8332303bf0e
noncomputable def c1011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1011tl c1011tr
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1011t⟩
theorem c1011tl_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tl.values = true := by
  decide +kernel
theorem c1011tr_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tr.values = true := by
  decide +kernel
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1011tl c1011tr (by decide +kernel) c1011tl_closed c1011tr_closed
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 795988637
noncomputable def c1012tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1012tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc7c3dfcf40f1fff3c31fcc7cf1
noncomputable def c1012tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1012tll c1012tlr
noncomputable def c1012trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e303bc0e0c383323ff7ffd00c800e
noncomputable def c1012trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff330ccf3333ccfce333bcce0f3bfce
noncomputable def c1012tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1012trl c1012trr
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1012t⟩
theorem c1012tll_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tll.values = true := by
  decide +kernel
theorem c1012tlr_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tlr.values = true := by
  decide +kernel
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1012tll c1012tlr (by decide +kernel) c1012tll_closed c1012tlr_closed
theorem c1012trl_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012trl.values = true := by
  decide +kernel
theorem c1012trr_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012trr.values = true := by
  decide +kernel
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1012trl c1012trr (by decide +kernel) c1012trl_closed c1012trr_closed
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 859988637
noncomputable def c1013tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4b5438200014d50e0b2748000382cdf20000e080000df03820000000ca0400280037ad000000006000558000180000a00016312748000382
noncomputable def c1013tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f9b800cd66000e01cb59807cea9aa5ecdf3aa6a978f9b800cd6601f2000e4f807c819aa5e000001be0580000e5aa1e0001aa6a87b37c819aa5e
noncomputable def c1013tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538113529358) c1013tll c1013tlr
noncomputable def c1013trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7cd354beacdf34d52fa807c8072bea01f2cd52fab37cb354bea3e6f4d5359af9bd354d663e6ecd5359af9bb354d66000f4d5359b37c800cbea
noncomputable def c1013trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbe6faa6b34c0038e5acd3000faa6b34cf9bea9acd33e6e000f32cf9b819acd3be4e000120ef9b8000cb3000e01bf30ef9b819acd3
noncomputable def c1013tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1001666905219) c1013trl c1013trr
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 993348966) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x354d0e5a03354d519aa007200de00300018000), (unpackWindows 11 3 5 0x19be407cdf373e6f93a5274df273a4e001c0028000), c1013t⟩
theorem c1013tll_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tll.values = true := by
  decide +kernel
theorem c1013tlr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tlr.values = true := by
  decide +kernel
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538113529358) c1013tll c1013tlr (by decide +kernel) c1013tll_closed c1013tlr_closed
theorem c1013trl_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013trl.values = true := by
  decide +kernel
theorem c1013trr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013trr.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1001666905219) c1013trl c1013trr (by decide +kernel) c1013trl_closed c1013trr_closed
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 993348966) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 1051988637
noncomputable def c1014tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c1014tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7ffc03c43fc03f0cfcf3f0ffc
noncomputable def c1014tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1014tll c1014tlr
noncomputable def c1014trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc38c0ef0383323ff7ffd00c800e
noncomputable def c1014trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cffcefc383ce3f38c33
noncomputable def c1014tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1014trl c1014trr
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1014t⟩
theorem c1014tll_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tll.values = true := by
  decide +kernel
theorem c1014tlr_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tlr.values = true := by
  decide +kernel
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1014tll c1014tlr (by decide +kernel) c1014tll_closed c1014tlr_closed
theorem c1014trl_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014trl.values = true := by
  decide +kernel
theorem c1014trr_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014trr.values = true := by
  decide +kernel
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1014trl c1014trr (by decide +kernel) c1014trl_closed c1014trr_closed
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 1179988637
noncomputable def c1015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30cc83ce33cc0f100c3c3030f0cfd
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1015t⟩
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  decide +kernel
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 92788637
noncomputable def c1016tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1016tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c1016tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1016tll c1016tlr
noncomputable def c1016trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x380320cc83f20ff4ffd03f4cfdf3f7ffd
noncomputable def c1016trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3bfce030ff0ef03830e3c383ce
noncomputable def c1016tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1016trl c1016trr
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1016t⟩
theorem c1016tll_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tll.values = true := by
  decide +kernel
theorem c1016tlr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tlr.values = true := by
  decide +kernel
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1016tll c1016tlr (by decide +kernel) c1016tll_closed c1016tlr_closed
theorem c1016trl_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016trl.values = true := by
  decide +kernel
theorem c1016trr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016trr.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1016trl c1016trr (by decide +kernel) c1016trl_closed c1016trr_closed
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 156788637
noncomputable def c1017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4f3c03c403df3c3ff000c3c30fcc0c3c
noncomputable def c1017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30fc83ce030c33233f43fd3ff40f2
noncomputable def c1017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1017tl c1017tr
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1017t⟩
theorem c1017tl_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tl.values = true := by
  decide +kernel
theorem c1017tr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tr.values = true := by
  decide +kernel
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1017tl c1017tr (by decide +kernel) c1017tl_closed c1017tr_closed
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 220788637
noncomputable def c1018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c30e0f383323ff403200380f130f0f3cf3c0030f0c3f30ffc0cfd
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1018t⟩
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  decide +kernel
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 412788637
noncomputable def c1019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf380c33ff40f133f433230f3cf0ffc033000c3c30fcc0f3c
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1019t⟩
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  decide +kernel
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 476788637
noncomputable def c1020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c1020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30fc83ce030cffd03c4cfd0ff4332
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1020t⟩
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tl.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tr.values = true := by
  decide +kernel
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 540788637
noncomputable def c1021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce030cffd03c4cfd0ccbff030f3f3000c3c30f3c0f3c
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1021t⟩
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  decide +kernel
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 604788637
noncomputable def c1022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3000c3030cc8cfd3ff43ce3cf3ff030f3f3000c3c30f3c00f1
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1022t⟩
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  decide +kernel
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 732788637
noncomputable def c1023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce03ccffd03c4cfd0ccbff030f3f3000c3c30f3c0f3c
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1023t⟩
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  decide +kernel
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 796788637
noncomputable def c1024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc0ce0f38ffd3cf4cfd0cc80f130f0f3cf3c0030f0c3f30ffc0c3d
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1024t⟩
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  decide +kernel
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 860788637
noncomputable def c1025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf0e0f3800e3ff40320cc8c0e
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1025t⟩
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tl.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tr.values = true := by
  decide +kernel
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 1052788637
noncomputable def c1026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc7ffc03c7cfcfcf0cfc3ff3c3cffc0c3cf3c0030f0c3f300fc0f3c
noncomputable def c1026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33f3bfcefc3830e3c383ce3038332003bffdf3f4ffd00cbc0e
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1026t⟩
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tl.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tr.values = true := by
  decide +kernel
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 1116788637
noncomputable def c1027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f1fff00f1f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33f3bfcefc3830e3c383ce3038332003bffdf3f4ffd00cbc0e
noncomputable def c1027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1027tl c1027tr
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1027t⟩
theorem c1027tl_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tl.values = true := by
  decide +kernel
theorem c1027tr_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tr.values = true := by
  decide +kernel
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1027tl c1027tr (by decide +kernel) c1027tl_closed c1027tr_closed
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 1180788637
noncomputable def c1028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30f380f30cc8cfd3ff43f23cf3ff030f3f3000c3c30f3c00f1
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1028t⟩
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  decide +kernel
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 1244788637
noncomputable def c1029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f30cc8cfd3ff43ce3cf3ff030f3f3000c3c30f3c00f1
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1029t⟩
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  decide +kernel
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 1372948637
noncomputable def c1030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffcf0f0cfcf3f03f0cfc00f000c3c30c3c0c3c
noncomputable def c1030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0fff383030c3fcfd0f3bff10fc4ff133f4fce
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1030t⟩
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tl.values = true := by
  decide +kernel
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tr.values = true := by
  decide +kernel
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 2652948637
noncomputable def c1031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc70f10fc7ffcf3f0ffc03c7c3ccfc0c3cc3c0030f0c00f00fc0cfc
noncomputable def c1031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0ffc0f3033c0c30fff3b3ce3f3bcfdffc4cfd0f38303
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1031t⟩
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tl.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tr.values = true := by
  decide +kernel
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 5212948637
noncomputable def c1032tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3f033fcc03f3f03c003f0f0fcf0fc303f030fc3f030000c0f03000fc0303c
noncomputable def c1032tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3f730fd3ffc43ff1cffc7fff133fc40ff1c3fc400f13cff3f3fcc03c7cff1
noncomputable def c1032tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209916) c1032tll c1032tlr
noncomputable def c1032trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c0c3f03c3c0ff3ce03c0ccf03ccf3bc3ce0cf3b03cefc3f403ce30f38f3ce
noncomputable def c1032trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc3fff0f0fc3ccf0ff3c3f3f0f03c3cc3c3f0f0c03c33fc0fff03c0f0f0f0f
noncomputable def c1032tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212739) c1032trl c1032trr
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1032t⟩
theorem c1032tll_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032tll.values = true := by
  decide +kernel
theorem c1032tlr_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032tlr.values = true := by
  decide +kernel
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209916) c1032tll c1032tlr (by decide +kernel) c1032tll_closed c1032tlr_closed
theorem c1032trl_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032trl.values = true := by
  decide +kernel
theorem c1032trr_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032trr.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212739) c1032trl c1032trr (by decide +kernel) c1032trl_closed c1032trr_closed
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part149
