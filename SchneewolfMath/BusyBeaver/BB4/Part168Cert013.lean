import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c875M : Machine 4 := unpackMachine4 15111909217
noncomputable def c875tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ccfc000f00fcc33f30cc3c33c300ccc33030000c030300f0c33330
noncomputable def c875tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd03334cf0d33034c30d0033400f100fc4c331300c4cc3133cc4c00d
noncomputable def c875tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c875tll c875tlr
noncomputable def c875trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330c2cf3083f020cc0b3302cfc083c02cf008300230f34cfcdcc0080302
noncomputable def c875trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cfccf3f300fc0c3f330fc3cce030cc3c0ecff08300e0c338003f
noncomputable def c875tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c875trl c875trr
noncomputable def c875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c875tl c875tr
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c875t⟩
theorem c875tll_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tll.values = true := by
  decide +kernel
theorem c875tlr_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tlr.values = true := by
  decide +kernel
theorem c875tl_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c875tll c875tlr (by decide +kernel) c875tll_closed c875tlr_closed
theorem c875trl_closed : every (GhostNGram.checkLocal c875M c875S 2) c875trl.values = true := by
  decide +kernel
theorem c875trr_closed : every (GhostNGram.checkLocal c875M c875S 2) c875trr.values = true := by
  decide +kernel
theorem c875tr_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c875trl c875trr (by decide +kernel) c875trl_closed c875trr_closed
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 2) c875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c875tl c875tr (by decide +kernel) c875tl_closed c875tr_closed
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 15303909217
noncomputable def c876tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc33f30cc3c33cf00ccc33330000c33030cf0c03f30
noncomputable def c876tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f340ccd33334c3cd33cc400f1300c4cc3130cc4c0cd
noncomputable def c876tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c876tll c876tlr
noncomputable def c876trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff0b30c2cf30b33c2ccc083f02cf00803020cc0b3f02
noncomputable def c876trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cfc0c3f330fcc33f00fcc0ff30f0380c33003ccc03f
noncomputable def c876tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c876trl c876trr
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c876t⟩
theorem c876tll_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tll.values = true := by
  decide +kernel
theorem c876tlr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tlr.values = true := by
  decide +kernel
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c876tll c876tlr (by decide +kernel) c876tll_closed c876tlr_closed
theorem c876trl_closed : every (GhostNGram.checkLocal c876M c876S 2) c876trl.values = true := by
  decide +kernel
theorem c876trr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876trr.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c876trl c876trr (by decide +kernel) c876trl_closed c876trr_closed
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 2) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 14343917217
noncomputable def c877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff0c300fcf030c0f303030cc0203370cd03c403030c3031c3c4c0e
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c877t⟩
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  decide +kernel
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 14087973217
noncomputable def c878tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc4c031003c40ff0000c330300cfc03ff0
noncomputable def c878tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc33ce0ff3b300230ff40ffd33ff4300e
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c878t⟩
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tl.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tr.values = true := by
  decide +kernel
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 2) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 14471989217
noncomputable def c879tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff4c0fd333f4cf31300c4cc31003c43ff00cfc333f0cf0c00030cc0c00c30cfcc33ff0
noncomputable def c879tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf3f330fc0f3f03c0c300e0f038c03f0ff0b33c203f0b3f02cc00b3c020cf0b3fc2
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c879t⟩
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 2) c879tl.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 2) c879tr.values = true := by
  decide +kernel
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 2) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 15111989217
noncomputable def c880tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3d303f403f1300c400f1300f43cf00cfc030f0000c33030033c03ff0
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cfc0f330c3383cce300fc33c203f0830c203ff730020f308300e
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c880t⟩
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tl.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 2) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 15303989217
noncomputable def c881tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33002003c4c0fd03ff43ff0000c330300cfc0c031
noncomputable def c881tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc0ff3300fc0cf303f08300e03ccc03f3
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c881t⟩
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tl.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tr.values = true := by
  decide +kernel
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 2) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 14215997217
noncomputable def c882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fcf0cc0e0f0cfc3c3f70f103f703100c0c3003c4c02
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c882t⟩
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  decide +kernel
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 14279997217
noncomputable def c883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300803d03f70fdc0c40f100c0c3000c70f1
noncomputable def c883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff3c33f0c03f030f0c330380cec3383c3
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c883t⟩
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tl.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tr.values = true := by
  decide +kernel
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 14535997217
noncomputable def c884tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fd00ff400f100cc40f3103cf433f00ffc030f0000c330300f3c0c031
noncomputable def c884tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc0f3f0cf0c0fc3300fc3fc20c0383cc2cc00830c20cf080cc3
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c884t⟩
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 2) c884tl.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 2) c884tr.values = true := by
  decide +kernel
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 2) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 14599997217
noncomputable def c885tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c70310cc733133c0ff000c0c303cc0031
noncomputable def c885tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc020c0b3fd000b00203f70fdcfc703dccf43fd
noncomputable def c885tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c885tll c885tlr
noncomputable def c885trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce3f3830ecc38f0e003b00e3c08cc23f08c0e
noncomputable def c885trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc03fc0fc33f0f0f3c3c00cc03330cfc3
noncomputable def c885tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c885trl c885trr
noncomputable def c885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c885tl c885tr
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c885t⟩
theorem c885tll_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tll.values = true := by
  decide +kernel
theorem c885tlr_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tlr.values = true := by
  decide +kernel
theorem c885tl_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c885tll c885tlr (by decide +kernel) c885tll_closed c885tlr_closed
theorem c885trl_closed : every (GhostNGram.checkLocal c885M c885S 1) c885trl.values = true := by
  decide +kernel
theorem c885trr_closed : every (GhostNGram.checkLocal c885M c885S 1) c885trr.values = true := by
  decide +kernel
theorem c885tr_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c885trl c885trr (by decide +kernel) c885trl_closed c885trr_closed
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c885tl c885tr (by decide +kernel) c885tl_closed c885tr_closed
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 14663997217
noncomputable def c886tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1c0c733103c4cf000c0c303cc0ff0
noncomputable def c886tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc2cff4c023c0b0fdc0f733d03f43fd
noncomputable def c886tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c886tll c886tlr
noncomputable def c886trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303c00cc030c0cfce3038f0e3338003
noncomputable def c886trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccff03f0cfcfc3330c3c3cf0c03f
noncomputable def c886tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c886trl c886trr
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c886t⟩
theorem c886tll_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tll.values = true := by
  decide +kernel
theorem c886tlr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tlr.values = true := by
  decide +kernel
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c886tll c886tlr (by decide +kernel) c886tll_closed c886tlr_closed
theorem c886trl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886trl.values = true := by
  decide +kernel
theorem c886trr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886trr.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c886trl c886trr (by decide +kernel) c886trl_closed c886trr_closed
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 14919997217
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30380fdc3f4c0203c70f100c0c30c0c703d
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcff3ffcc03ff3cc3f3333bcce33cf3f3
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 15175997217
noncomputable def c888tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff4c0fd30ff400f1000c33030300c40ff1
noncomputable def c888tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc0ff30ffcc3fcecc008300e0cf3833f3
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c888t⟩
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tl.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tr.values = true := by
  decide +kernel
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 2) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 15239997217
noncomputable def c889tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f100f733103c70f133c0ff000c0c303cc3031
noncomputable def c889tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c23308c023c080c2c3f43fd0cf733d03f73fd
noncomputable def c889tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c889tll c889tlr
noncomputable def c889trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce0ccccce0f3b3ce3c380cecf08fc2303b0ce
noncomputable def c889trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccfcff300ff03f33cc3f33ccc0f3c3cf3f3
noncomputable def c889tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c889trl c889trr
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c889t⟩
theorem c889tll_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tll.values = true := by
  decide +kernel
theorem c889tlr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tlr.values = true := by
  decide +kernel
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c889tll c889tlr (by decide +kernel) c889tll_closed c889tlr_closed
theorem c889trl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889trl.values = true := by
  decide +kernel
theorem c889trr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889trr.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c889trl c889trr (by decide +kernel) c889trl_closed c889trr_closed
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 18311845297
noncomputable def c890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc0300ffc0e3008c0e000ccf103c70f1c030030c0c000cc0c7cf1
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c890t⟩
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  decide +kernel
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 18311845377
noncomputable def c891t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc03f0c00c300e0000f30030c00800f100008c00c000c0000c300c73002
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c891t⟩
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 2) c891t.values = true := by
  decide +kernel
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 18311845397
noncomputable def c892t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33003300fc300e0000c3003300c400f1000c0000c300333002
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c892t⟩
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 2) c892t.values = true := by
  decide +kernel
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 18311845557
noncomputable def c893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03ff038c023038c0333c40f1c3c703c00c003cc0c7cf1
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c893t⟩
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  decide +kernel
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 18311845577
noncomputable def c894tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330830c2cc30b3c02003c73002ccc08cc3130cf0c031330f00030030c0c03c00cf0c331
noncomputable def c894tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33f330fc033fcf30f30c30f30cc03fccc0f3c0300c0c3c0ecf308300ecc00c30c3
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c894t⟩
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tl.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tr.values = true := by
  decide +kernel
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 2) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 18311845597
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf1cc00800f1303c40cf100cf0c33c000c00330300f0c031
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fc0cc30f30f3cc3cc00c30c3cc038330eccc3b30c3
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 2) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 18375893217
noncomputable def c896tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1333c4c031003c4c0f100cc03330000c03030cc0c33330
noncomputable def c896tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33003300ff300e0cc3b330e33337300200334c0cd03334300e
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c896t⟩
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tl.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tr.values = true := by
  decide +kernel
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 2) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 18375973217
noncomputable def c897tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f400f103fc4c03d03fc03ff0000c030f00cfc0c031
noncomputable def c897tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f0cf383fcecc00f300230ff40ffd33ff4300e
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c897t⟩
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tl.values = true := by
  decide +kernel
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tr.values = true := by
  decide +kernel
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 2) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 18631901217
noncomputable def c898tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xd9bdf67e0036767d9f800d9d9ef7d80366fb3df600d98df67e0036601bdf600d98def7d8000000006010d980001802b66000df600d9bdef7d8
noncomputable def c898tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a1a000ed340028df6c350000f7db0d400059f6c350000fb614540028ed8aa10000000ca040005b0a2810000fb60a040540076c35
noncomputable def c898tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548578945) c898tll c898tlr
noncomputable def c898trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaf7da188002bed882a016a01da1880028df6862001afb3ed34a828000302001a37bed34006bdefb4d001b67bed34002800040e
noncomputable def c898trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa3b41b5c006bdf69c3001b67da70c006bed89c32a1a000266c05680769c301500019a5c0003ed069700016c41a5c0068df69c3
noncomputable def c898tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 765421666) c898trl c898trr
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23220124493) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x7db167d9efb0df600ecfb3ecf7bdef1bde01bc0018000), (unpackWindows 6 3 5 0xa8680ad001a02a00028000), c898t⟩
theorem c898tll_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tll.values = true := by
  decide +kernel
theorem c898tlr_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tlr.values = true := by
  decide +kernel
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548578945) c898tll c898tlr (by decide +kernel) c898tll_closed c898tlr_closed
theorem c898trl_closed : every (GhostNGram.checkLocal c898M c898S 2) c898trl.values = true := by
  decide +kernel
theorem c898trr_closed : every (GhostNGram.checkLocal c898M c898S 2) c898trr.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 765421666) c898trl c898trr (by decide +kernel) c898trl_closed c898trr_closed
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 2) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23220124493) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 18631909217
noncomputable def c899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ff30e303830e30cf0f1333703100c3c3003c4c02
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c899t⟩
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  decide +kernel
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 18631981217
noncomputable def c900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f4cfdffc73f13fc703df3c70f133c703100c3c3003c43f1
noncomputable def c900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fff3bcce3f38c33f038c023038ffd0ff73fdfff4cce
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c900t⟩
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tl.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tr.values = true := by
  decide +kernel
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 18631989217
noncomputable def c901tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3ff703fd03ff730fdc03f430fd00ff400f13ffc0c0313cfc000303c0c033f00ffc000fd
noncomputable def c901tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300fc3f33cfccf303303f38cfce03ccc03ce33f08300e30f0b3ffdcc00803c203f08c3ce
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c901t⟩
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 2) c901tl.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 2) c901tr.values = true := by
  decide +kernel
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 2) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 18631997217
noncomputable def c902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cfcfd3008c0e03c70f100c3c30c0c4cfd
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff00ff03ff0ffcff
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c902t⟩
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tl.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 19015893217
noncomputable def c903tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf1003c4c0f1033c73330000c003300ccc0c031
noncomputable def c903tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f0cc3b330ecc0cc300e03334cccdcc00b300e
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c903t⟩
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tl.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tr.values = true := by
  decide +kernel
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 2) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 19015973217
noncomputable def c904tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f400f103fc43ff0000c033f003fc0c031
noncomputable def c904tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc3fcecc0cc300e03ff4cffdcc00833ce
noncomputable def c904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c904tl c904tr
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c904t⟩
theorem c904tl_closed : every (GhostNGram.checkLocal c904M c904S 2) c904tl.values = true := by
  decide +kernel
theorem c904tr_closed : every (GhostNGram.checkLocal c904M c904S 2) c904tr.values = true := by
  decide +kernel
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 2) c904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c904tl c904tr (by decide +kernel) c904tl_closed c904tr_closed
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 19079893217
noncomputable def c905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc3300fc0ce303bc0ec33800d33c7cf103c4030c0c3031c3c4c02
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c905t⟩
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  decide +kernel
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 20487853277
noncomputable def c906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1cfc40f100c7031c3c7cf003330f000c00f033c30cc
noncomputable def c906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fccce0038c0ef338fcdff343cdffc700dcf34c02
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c906t⟩
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tl.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tr.values = true := by
  decide +kernel
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 20487853297
noncomputable def c907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc73f1c0c40f1c3c7cf003330f000c00f033c30cc
noncomputable def c907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f3038ccef338fcdff343cdffc700dcf34c02
noncomputable def c907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c907tl c907tr
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c907t⟩
theorem c907tl_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tl.values = true := by
  decide +kernel
theorem c907tr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tr.values = true := by
  decide +kernel
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c907tl c907tr (by decide +kernel) c907tl_closed c907tr_closed
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 20487853497
noncomputable def c908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f13fc70f1c0c40f10fc7cf003f30f000c00f033c30fc
noncomputable def c908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0fcc3f333bcce00fffcd300b3cdc0343cd3f34c0e
noncomputable def c908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c908tl c908tr
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c908t⟩
theorem c908tl_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tl.values = true := by
  decide +kernel
theorem c908tr_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tr.values = true := by
  decide +kernel
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c908tl c908tr (by decide +kernel) c908tl_closed c908tr_closed
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 20487861217
noncomputable def c909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f103c70f1cfc7cf000c70f000c00f033c3031
noncomputable def c909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fccce3008c0ef33b3cd3f370cdc0340cd0f37fcd
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c909t⟩
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tl.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tr.values = true := by
  decide +kernel
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 20551869217
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3700d3fc43f1cfc7ff103c7cf0c0c70f000c00f033c30f1
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f000cccef33b0030338c02303bfcdcf34fcd000b0ce
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 20615869217
noncomputable def c911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300dffc400dcfc70f10fc4ff1c0c7cf000c70f000c00f033c00f1
noncomputable def c911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f000cccef33b0030338c02303bfcdcf34fcd000b0ce
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c911t⟩
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tl.values = true := by
  decide +kernel
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tr.values = true := by
  decide +kernel
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 20679869217
noncomputable def c912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3700d3fc43f1cfc7ff103c7cf0c0c70f000c00f033c30f1
noncomputable def c912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f000cccef33b0030338c02303bfcdcf34fcd000b0ce
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c912t⟩
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tl.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tr.values = true := by
  decide +kernel
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 20743869217
noncomputable def c913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3700d3fc43f1cfc7ff103c7cf0c0c70f000c00f033c30f1
noncomputable def c913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f000cccef33b0030338c02303bfcdcf34fcd000b0ce
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c913t⟩
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tl.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tr.values = true := by
  decide +kernel
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 20871869217
noncomputable def c914tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4cf0f3c0031f0c00f000c303030c30f0
noncomputable def c914tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337ff1003700d0fc73f1c3c4cf1f3c4ff1
noncomputable def c914tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c914tll c914tlr
noncomputable def c914trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc038002300800ecf34fcd3337ccd0f37fcd
noncomputable def c914trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f000f00300fcccef0380cec33bcce
noncomputable def c914tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c914trl c914trr
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c914t⟩
theorem c914tll_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tll.values = true := by
  decide +kernel
theorem c914tlr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tlr.values = true := by
  decide +kernel
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c914tll c914tlr (by decide +kernel) c914tll_closed c914tlr_closed
theorem c914trl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914trl.values = true := by
  decide +kernel
theorem c914trr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914trr.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c914trl c914trr (by decide +kernel) c914trl_closed c914trr_closed
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 20999869217
noncomputable def c915t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc03fcc008300e00338000d00f34c031000c030f0003c40002
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c915t⟩
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 2) c915t.values = true := by
  decide +kernel
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 21063869217
noncomputable def c916t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc03fcc008300e00338000d00f34c031000c030f0003c40002
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c916t⟩
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 2) c916t.values = true := by
  decide +kernel
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 21191869217
noncomputable def c917tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c7cf000c70f000c0c3003c0cf0
noncomputable def c917tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33400dc034ff1c3c43f1cfc7ff1
noncomputable def c917tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c917tll c917tlr
noncomputable def c917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff03300ffccec338cce00ccc0e300800eff343cdcf34fcd00080ce
noncomputable def c917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c917tl c917tr
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c917t⟩
theorem c917tll_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tll.values = true := by
  decide +kernel
theorem c917tlr_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tlr.values = true := by
  decide +kernel
theorem c917tl_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c917tll c917tlr (by decide +kernel) c917tll_closed c917tlr_closed
theorem c917tr_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tr.values = true := by
  decide +kernel
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c917tl c917tr (by decide +kernel) c917tl_closed c917tr_closed
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 21319869217
noncomputable def c918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3700d3fc43f1cfc7ff103c7cf0c0c70f000c00f033c30f1
noncomputable def c918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f00ccccef33b0330338c02303bfcdcf34fcd000b0ce
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c918t⟩
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tl.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tr.values = true := by
  decide +kernel
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 21383869217
noncomputable def c919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cd003700d3fc43f1cfc7ff103c7cf0c0c70f000c00f033c30f1
noncomputable def c919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff0cc03fc0cfcce00ccc33c338c0e03380023f37fcd3008cce
noncomputable def c919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c919tl c919tr
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c919t⟩
theorem c919tl_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tl.values = true := by
  decide +kernel
theorem c919tr_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tr.values = true := by
  decide +kernel
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c919tl c919tr (by decide +kernel) c919tl_closed c919tr_closed
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 21511869217
noncomputable def c920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3700d3fc43f1cfc7ff103c7cf0c0c70f000c00f033c30f1
noncomputable def c920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f00ccccef33b0330338c02303bfcdcf34fcd000b0ce
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c920t⟩
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 1) c920tl.values = true := by
  decide +kernel
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 1) c920tr.values = true := by
  decide +kernel
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 21575869217
noncomputable def c921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc037ff100373f1f3c43f13fc70f1c0c40f133c003003c30f0f3c0cf1
noncomputable def c921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc0cc03ff33b0ce3338033f038c02303bfcdcf34fcd00080ce
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c921t⟩
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tl.values = true := by
  decide +kernel
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tr.values = true := by
  decide +kernel
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 21639869217
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x8030d00f3400f1000c030f0300c4000d
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc003300ccc00ce003080cc20c0380cce
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 2) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 2) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 2) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 21703869217
noncomputable def c923t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03f00fcc0ff3000cc300e0033800f300008000d00f34c031000c030f0003c73002
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c923t⟩
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 2) c923t.values = true := by
  decide +kernel
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 20551877217
noncomputable def c924tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfc0cf000c00f0c3c3cf0
noncomputable def c924tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc034ff1ffc43f1c0c40f1c3c73f1
noncomputable def c924tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c924tll c924tlr
noncomputable def c924trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf338c0e333bfcd0f373cd3f34c02
noncomputable def c924trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fff3800300fc0ff
noncomputable def c924tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c924trl c924trr
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c924t⟩
theorem c924tll_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tll.values = true := by
  decide +kernel
theorem c924tlr_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tlr.values = true := by
  decide +kernel
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c924tll c924tlr (by decide +kernel) c924tll_closed c924tlr_closed
theorem c924trl_closed : every (GhostNGram.checkLocal c924M c924S 1) c924trl.values = true := by
  decide +kernel
theorem c924trr_closed : every (GhostNGram.checkLocal c924M c924S 1) c924trr.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c924trl c924trr (by decide +kernel) c924trl_closed c924trr_closed
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 20615877217
noncomputable def c925tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c925tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc034ff1ffc43f1c0c40f1c3c73f1
noncomputable def c925tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c925tll c925tlr
noncomputable def c925trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf338c0e333bfcd0f373cd3f34c02
noncomputable def c925trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fff3800300fc0ff
noncomputable def c925tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c925trl c925trr
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c925t⟩
theorem c925tll_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tll.values = true := by
  decide +kernel
theorem c925tlr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tlr.values = true := by
  decide +kernel
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c925tll c925tlr (by decide +kernel) c925tll_closed c925tlr_closed
theorem c925trl_closed : every (GhostNGram.checkLocal c925M c925S 1) c925trl.values = true := by
  decide +kernel
theorem c925trr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925trr.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c925trl c925trr (by decide +kernel) c925trl_closed c925trr_closed
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 20679877217
noncomputable def c926tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c926tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc337ff1c0373f103c70f10fc4ff1
noncomputable def c926tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c926tll c926tlr
noncomputable def c926trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce3038ccef338002cf34fcdff34c02
noncomputable def c926trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f000f00300fc0ff
noncomputable def c926tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c926trl c926trr
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c926t⟩
theorem c926tll_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tll.values = true := by
  decide +kernel
theorem c926tlr_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tlr.values = true := by
  decide +kernel
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c926tll c926tlr (by decide +kernel) c926tll_closed c926tlr_closed
theorem c926trl_closed : every (GhostNGram.checkLocal c926M c926S 1) c926trl.values = true := by
  decide +kernel
theorem c926trr_closed : every (GhostNGram.checkLocal c926M c926S 1) c926trr.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c926trl c926trr (by decide +kernel) c926trl_closed c926trr_closed
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 20743877217
noncomputable def c927tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfc0cf000c00f0c3c3cf0
noncomputable def c927tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc034ff1ffc43f1c0c40f1c3c73f1
noncomputable def c927tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c927tll c927tlr
noncomputable def c927trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf338c0e333bfcd0f373cd3f34c02
noncomputable def c927trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fff3800300fc0ff
noncomputable def c927tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c927trl c927trr
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c927t⟩
theorem c927tll_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tll.values = true := by
  decide +kernel
theorem c927tlr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tlr.values = true := by
  decide +kernel
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c927tll c927tlr (by decide +kernel) c927tll_closed c927tlr_closed
theorem c927trl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927trl.values = true := by
  decide +kernel
theorem c927trr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927trr.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c927trl c927trr (by decide +kernel) c927trl_closed c927trr_closed
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 20871877217
noncomputable def c928tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c303003c0cf0
noncomputable def c928tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc4cf1c0c40f1c3c7cf1
noncomputable def c928tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c928tll c928tlr
noncomputable def c928trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce3008c0ef038fcdc3343cdcf37fcd
noncomputable def c928trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f3f3bfce000f03f
noncomputable def c928tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c928trl c928trr
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c928t⟩
theorem c928tll_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tll.values = true := by
  decide +kernel
theorem c928tlr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tlr.values = true := by
  decide +kernel
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c928tll c928tlr (by decide +kernel) c928tll_closed c928tlr_closed
theorem c928trl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928trl.values = true := by
  decide +kernel
theorem c928trr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928trr.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c928trl c928trr (by decide +kernel) c928trl_closed c928trr_closed
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 20935877217
noncomputable def c929tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c929tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc034ff1ffc43f1c0c40f1c3c73f1
noncomputable def c929tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c929tll c929tlr
noncomputable def c929trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf338c0e333bfcd0f373cd3f34c02
noncomputable def c929trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fff3800300fc0ff
noncomputable def c929tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c929trl c929trr
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c929t⟩
theorem c929tll_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tll.values = true := by
  decide +kernel
theorem c929tlr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tlr.values = true := by
  decide +kernel
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c929tll c929tlr (by decide +kernel) c929tll_closed c929tlr_closed
theorem c929trl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929trl.values = true := by
  decide +kernel
theorem c929trr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929trr.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c929trl c929trr (by decide +kernel) c929trl_closed c929trr_closed
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 20999877217
noncomputable def c930tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fc3f0f000fc0c3f0f03c030f0000c000f0303c0f0f0
noncomputable def c930tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c4fff0fffc0003133fc3cff03cfc3f3f003fc03ff0
noncomputable def c930tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c930tlll c930tllr
noncomputable def c930tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300343ff13ffc7fff13cfc7f3f1003c403f10cfc40ff1
noncomputable def c930tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcd0cf34f3cdfcf34c3cd30337c0cd00f37c3cd
noncomputable def c930tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c930tlrl c930tlrr
noncomputable def c930tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245809) c930tll c930tlr
noncomputable def c930trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0383002cc008000efff34c002f3f343fcd3ff37c002
noncomputable def c930trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffce3cf3bf3ce0ff3bf0cefc03830ce3c33833ce
noncomputable def c930trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c930trll c930trlr
noncomputable def c930trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03fcc03ff00fc00fffc00c003fc000c30033c00f003f
noncomputable def c930trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfff03fff0fff33ffcc3fff03fc03ffc0fffc3ff
noncomputable def c930trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49407) c930trrl c930trrr
noncomputable def c930tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262094) c930trl c930trr
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c930t⟩
theorem c930tlll_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tlll.values = true := by
  decide +kernel
theorem c930tllr_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tllr.values = true := by
  decide +kernel
theorem c930tll_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c930tlll c930tllr (by decide +kernel) c930tlll_closed c930tllr_closed
theorem c930tlrl_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tlrl.values = true := by
  decide +kernel
theorem c930tlrr_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tlrr.values = true := by
  decide +kernel
theorem c930tlr_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c930tlrl c930tlrr (by decide +kernel) c930tlrl_closed c930tlrr_closed
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245809) c930tll c930tlr (by decide +kernel) c930tll_closed c930tlr_closed
theorem c930trll_closed : every (GhostNGram.checkLocal c930M c930S 2) c930trll.values = true := by
  decide +kernel
theorem c930trlr_closed : every (GhostNGram.checkLocal c930M c930S 2) c930trlr.values = true := by
  decide +kernel
theorem c930trl_closed : every (GhostNGram.checkLocal c930M c930S 2) c930trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c930trll c930trlr (by decide +kernel) c930trll_closed c930trlr_closed
theorem c930trrl_closed : every (GhostNGram.checkLocal c930M c930S 2) c930trrl.values = true := by
  decide +kernel
theorem c930trrr_closed : every (GhostNGram.checkLocal c930M c930S 2) c930trrr.values = true := by
  decide +kernel
theorem c930trr_closed : every (GhostNGram.checkLocal c930M c930S 2) c930trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49407) c930trrl c930trrr (by decide +kernel) c930trrl_closed c930trrr_closed
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262094) c930trl c930trr (by decide +kernel) c930trl_closed c930trr_closed
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 2) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 21191877217
noncomputable def c931tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c0c3003c0cf0
noncomputable def c931tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc034ff1ffc43f1c0c40f1c3c73f1
noncomputable def c931tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c931tll c931tlr
noncomputable def c931trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce3008c0e3338fcdc3343cdcf37fcd
noncomputable def c931trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fff3803300fc0ff
noncomputable def c931tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c931trl c931trr
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c931t⟩
theorem c931tll_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tll.values = true := by
  decide +kernel
theorem c931tlr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tlr.values = true := by
  decide +kernel
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c931tll c931tlr (by decide +kernel) c931tll_closed c931tlr_closed
theorem c931trl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931trl.values = true := by
  decide +kernel
theorem c931trr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931trr.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c931trl c931trr (by decide +kernel) c931trl_closed c931trr_closed
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 21319877217
noncomputable def c932tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfc0cf000c00f0c3c3cf0
noncomputable def c932tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc034ff1ffc43f1c0c40f1c3c73f1
noncomputable def c932tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c932tll c932tlr
noncomputable def c932trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf338c0e333bfcd0f373cd3f34c02
noncomputable def c932trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fff3803300fc0ff
noncomputable def c932tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c932trl c932trr
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c932t⟩
theorem c932tll_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tll.values = true := by
  decide +kernel
theorem c932tlr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tlr.values = true := by
  decide +kernel
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c932tll c932tlr (by decide +kernel) c932tll_closed c932tlr_closed
theorem c932trl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932trl.values = true := by
  decide +kernel
theorem c932trr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932trr.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c932trl c932trr (by decide +kernel) c932trl_closed c932trr_closed
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 21383877217
noncomputable def c933tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c933tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc337ff1c0373f103c70f10fc4ff1
noncomputable def c933tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c933tll c933tlr
noncomputable def c933trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fce333bcce3f38c02cf34fcdff34c0e
noncomputable def c933trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f30cfc3300fc0ff
noncomputable def c933tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c933trl c933trr
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c933t⟩
theorem c933tll_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tll.values = true := by
  decide +kernel
theorem c933tlr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tlr.values = true := by
  decide +kernel
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c933tll c933tlr (by decide +kernel) c933tll_closed c933tlr_closed
theorem c933trl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933trl.values = true := by
  decide +kernel
theorem c933trr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933trr.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c933trl c933trr (by decide +kernel) c933trl_closed c933trr_closed
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 21511877217
noncomputable def c934tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfc0cf000c00f0c3c3cf0
noncomputable def c934tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc034ff1ffc43f1c0c40f1c3c73f1
noncomputable def c934tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c934tll c934tlr
noncomputable def c934trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf338c0e333bfcd0f373cd3f34c02
noncomputable def c934trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fff3803300fc0ff
noncomputable def c934tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c934trl c934trr
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c934t⟩
theorem c934tll_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tll.values = true := by
  decide +kernel
theorem c934tlr_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tlr.values = true := by
  decide +kernel
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c934tll c934tlr (by decide +kernel) c934tll_closed c934tlr_closed
theorem c934trl_closed : every (GhostNGram.checkLocal c934M c934S 1) c934trl.values = true := by
  decide +kernel
theorem c934trr_closed : every (GhostNGram.checkLocal c934M c934S 1) c934trr.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c934trl c934trr (by decide +kernel) c934trl_closed c934trr_closed
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 21575877217
noncomputable def c935tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfc0cf000c00f0c3c3cf0
noncomputable def c935tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc034ff1ffc43f1c0c40f1c3c73f1
noncomputable def c935tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c935tll c935tlr
noncomputable def c935trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf338c0e333bfcd0f373cd3f34c02
noncomputable def c935trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fff3803300fc0ff
noncomputable def c935tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c935trl c935trr
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c935t⟩
theorem c935tll_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tll.values = true := by
  decide +kernel
theorem c935tlr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tlr.values = true := by
  decide +kernel
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c935tll c935tlr (by decide +kernel) c935tll_closed c935tlr_closed
theorem c935trl_closed : every (GhostNGram.checkLocal c935M c935S 1) c935trl.values = true := by
  decide +kernel
theorem c935trr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935trr.values = true := by
  decide +kernel
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c935trl c935trr (by decide +kernel) c935trl_closed c935trr_closed
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 21639877217
noncomputable def c936tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc3f3f0f0fc003f030fc033f0333c0f0f0fc3c3c0f0000c0c0f00c3c3ccf0
noncomputable def c936tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff13ffc7f3f10cfc4f3f103fc7fff0300c43ff033fc3cff03ffc000f1
noncomputable def c936tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4080) c936tlll c936tllr
noncomputable def c936tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cd30f34cccd30337c0cdf33340f0d33c34c30df0034030df0c37cf0d
noncomputable def c936tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0c20330b30023ff37ffcd30308cfcdf3f37f3cd0cf34f3cd03f343fcd
noncomputable def c936tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c936tlrl c936tlrr
noncomputable def c936tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c936tll c936tlr
noncomputable def c936trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf38f3ce3f3380cce0f33bfcce3c33bcfc20c0380fc230f0bc3c233f0bf0ce
noncomputable def c936trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff33003cc3f33fcccc0f333fccc03330cccfffce0ff38ffcec00ccf333
noncomputable def c936trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c936trll c936trlr
noncomputable def c936trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffc03ff033f300ffc03fc3cfc0ff3c3fcc03f3033cf0cf3c0fcf003f
noncomputable def c936trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcffff3ffc0fff30fffc3ffc3fffccff00fff0cfff03fc0cff333ff03ff
noncomputable def c936trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49407) c936trrl c936trrr
noncomputable def c936tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c936trl c936trr
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0xfcf0fc300), c936t⟩
theorem c936tlll_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tlll.values = true := by
  decide +kernel
theorem c936tllr_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tllr.values = true := by
  decide +kernel
theorem c936tll_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4080) c936tlll c936tllr (by decide +kernel) c936tlll_closed c936tllr_closed
theorem c936tlrl_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tlrl.values = true := by
  decide +kernel
theorem c936tlrr_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tlrr.values = true := by
  decide +kernel
theorem c936tlr_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c936tlrl c936tlrr (by decide +kernel) c936tlrl_closed c936tlrr_closed
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c936tll c936tlr (by decide +kernel) c936tll_closed c936tlr_closed
theorem c936trll_closed : every (GhostNGram.checkLocal c936M c936S 2) c936trll.values = true := by
  decide +kernel
theorem c936trlr_closed : every (GhostNGram.checkLocal c936M c936S 2) c936trlr.values = true := by
  decide +kernel
theorem c936trl_closed : every (GhostNGram.checkLocal c936M c936S 2) c936trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c936trll c936trlr (by decide +kernel) c936trll_closed c936trlr_closed
theorem c936trrl_closed : every (GhostNGram.checkLocal c936M c936S 2) c936trrl.values = true := by
  decide +kernel
theorem c936trrr_closed : every (GhostNGram.checkLocal c936M c936S 2) c936trrr.values = true := by
  decide +kernel
theorem c936trr_closed : every (GhostNGram.checkLocal c936M c936S 2) c936trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49407) c936trrl c936trrr (by decide +kernel) c936trrl_closed c936trrr_closed
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c936trl c936trr (by decide +kernel) c936trl_closed c936trr_closed
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 2) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 20487893217
noncomputable def c937tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f0cc3c03f30cccc00f30cfcc33c3000cc33030000c030300f0c03330
noncomputable def c937tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc0d30c34c3f1033c4ccf130034cf31003c4cc31cf3c0c03130cc4c0f1
noncomputable def c937tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c937tll c937tlr
noncomputable def c937trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cc2ccf0b3f02cf00b3302cc30803cd30f340ccd00334c0cd333373002
noncomputable def c937trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33f33cfcc03fcc33b3cce330ff330e0fc3b3c0ecc0383c0e0cc3b3f0e
noncomputable def c937tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c937trl c937trr
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c937t⟩
theorem c937tll_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tll.values = true := by
  decide +kernel
theorem c937tlr_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tlr.values = true := by
  decide +kernel
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c937tll c937tlr (by decide +kernel) c937tll_closed c937tlr_closed
theorem c937trl_closed : every (GhostNGram.checkLocal c937M c937S 2) c937trl.values = true := by
  decide +kernel
theorem c937trr_closed : every (GhostNGram.checkLocal c937M c937S 2) c937trr.values = true := by
  decide +kernel
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c937trl c937trr (by decide +kernel) c937trl_closed c937trr_closed
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 2) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 20551909217
noncomputable def c938tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc73cf0300c4cc310c3c330f0000c00f30003c03cf0
noncomputable def c938tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300233c3403cd30f34c00d033c403f130fc4cc0d
noncomputable def c938tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c938tll c938tlr
noncomputable def c938trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0eccf08300e0f0383f020f00b3c0203c0b3f02
noncomputable def c938trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f300fc0c3f330fc0c03cc3383ccecf338003f
noncomputable def c938tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c938trl c938trr
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 4 3 2 0xcc3300), c938t⟩
theorem c938tll_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tll.values = true := by
  decide +kernel
theorem c938tlr_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tlr.values = true := by
  decide +kernel
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c938tll c938tlr (by decide +kernel) c938tll_closed c938tlr_closed
theorem c938trl_closed : every (GhostNGram.checkLocal c938M c938S 2) c938trl.values = true := by
  decide +kernel
theorem c938trr_closed : every (GhostNGram.checkLocal c938M c938S 2) c938trr.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c938trl c938trr (by decide +kernel) c938trl_closed c938trr_closed
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 2) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 20615909217
noncomputable def c939tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc008cf0d00f34c00d003c403f1330340f31300c4cc31033c00030003c030f00f3c0cf31
noncomputable def c939tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cfccc3f03cfc003f0f3380c03300fc3c0eccf08300ecfc083c02cf0080f020cf0830ce
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c939t⟩
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tl.values = true := by
  decide +kernel
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tr.values = true := by
  decide +kernel
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 2) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 20679909217
noncomputable def c940t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fc0f020c0380c03003c403cd000c030f0300c73002
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c940t⟩
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 2) c940t.values = true := by
  decide +kernel
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 20743909217
noncomputable def c941tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f103fc4cf31330c4c331003c43cf000fc030f0000c000f0033c0c031
noncomputable def c941tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0b3302cc0083c02cf008cccd00f34cf0d33034c30d303343002
noncomputable def c941tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c941tll c941tlr
noncomputable def c941trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c0f030f33833ce0300c300e0f03b3cc2cfc0b30c2ccf0830ce
noncomputable def c941trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc0cff30cfc0f3f33cfc0c3f330fc003f0330c03c3300fc033f
noncomputable def c941tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 195) c941trl c941trr
noncomputable def c941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c941tl c941tr
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c941t⟩
theorem c941tll_closed : every (GhostNGram.checkLocal c941M c941S 2) c941tll.values = true := by
  decide +kernel
theorem c941tlr_closed : every (GhostNGram.checkLocal c941M c941S 2) c941tlr.values = true := by
  decide +kernel
theorem c941tl_closed : every (GhostNGram.checkLocal c941M c941S 2) c941tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c941tll c941tlr (by decide +kernel) c941tll_closed c941tlr_closed
theorem c941trl_closed : every (GhostNGram.checkLocal c941M c941S 2) c941trl.values = true := by
  decide +kernel
theorem c941trr_closed : every (GhostNGram.checkLocal c941M c941S 2) c941trr.values = true := by
  decide +kernel
theorem c941tr_closed : every (GhostNGram.checkLocal c941M c941S 2) c941tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 195) c941trl c941trr (by decide +kernel) c941trl_closed c941trr_closed
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 2) c941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c941tl c941tr (by decide +kernel) c941tl_closed c941tr_closed
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 20871909217
noncomputable def c942tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300233cc400f100f34c031000c030f00f3c0cc31
noncomputable def c942tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f0300cc03f330fc300e03c0b3f02ccf083c0e
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c942t⟩
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 2) c942tl.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 2) c942tr.values = true := by
  decide +kernel
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 2) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 20935909217
noncomputable def c943tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300233c3403cd3003400f100fc4cc0d330c40031300c430f0000c000f00f3c0cf31
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330fccf3f000fc3cce0300cc03f0f03b33c20c0380f020f00b3c02cfc0830ce
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c943t⟩
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 2) c943tl.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 2) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 2) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 20999909217
noncomputable def c944tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00800f100f340002300c4cc31000c030f00f3c0cf31
noncomputable def c944tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cfc0c03300fccc3f0c0383c0e03c0b3f02ccf080003
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c944t⟩
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 2) c944tl.values = true := by
  decide +kernel
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 2) c944tr.values = true := by
  decide +kernel
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 2) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 21063909217
noncomputable def c945tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf00800f100f373002300c4cc31000c030f00f3c0cf31
noncomputable def c945tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f0300cc03f330fc3c0ecfc0b33c20c0380003
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c945t⟩
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 2) c945tl.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 2) c945tr.values = true := by
  decide +kernel
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 2) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 21191909217
noncomputable def c946t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ccc03f03c0b300200c08300e03334c031003c43f30000c033300c3c003cd
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c946t⟩
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 2) c946t.values = true := by
  decide +kernel
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 21319909217
noncomputable def c947tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300200f3430023303403f130034cf0d33cc4c031330c430f0000c000f00f3c000f1
noncomputable def c947tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf3f030fccc3f000fc3cce030ccc03f0f03b33c20c0383f02cf0080f02cfc0830ce
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c947t⟩
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 2) c947tl.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 2) c947tr.values = true := by
  decide +kernel
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 2) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 21511909217
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3430023303403f130034cf0d33cc4c031330c430f0000c000f00f3c000f1
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330fccf3f000fc3cce030ccc03f0f03b33c20c0380f020f00b3c02cfc0830ce
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 2) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 2) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 2) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 21575909217
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300233cc400f100f34c031000c030f00f3c0cc31
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f030ccc03f330fc300e03c0b3f02ccf083c0e
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 2) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 2) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 2) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 21639909217
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3330203c0b3002003c403cdcf008cc3130cc43cf0000c030f0300c4cf31
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33f33cfcc03f030cc0333330ff33c20c0380cc20030b30c2cf3083c0e
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 2) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 21703909217
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c0203c0800f100f373002300c4cc31000c030f00f3c0cf31
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3f33cfc03f303fccc03f0f0380c33ccf0b3fc20c03800f3
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 2) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 2) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 2) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 20615917217
noncomputable def c952t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03300fc30cecc008300e0c00c03f130034c031000c030f0003c403cd
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c952t⟩
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 2) c952t.values = true := by
  decide +kernel
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 20679917217
noncomputable def c953t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fc03c20c0380f03003c403cd000c030f0300c73002
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c953t⟩
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 2) c953t.values = true := by
  decide +kernel
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
