import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c751M : Machine 4 := unpackMachine4 6151989217
noncomputable def c751tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f103fc4c031003c403f100fc033f0000c0c0f0033c00ff0
noncomputable def c751tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c23c3080ffd33ff73002303f4ccfdf00f4cf3df3cf4c3fd
noncomputable def c751tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c751tll c751tlr
noncomputable def c751trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ce0ff38f0ce0f338fcce0ff08300e3f30833c203f0830ce
noncomputable def c751trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f03c3c0ff33003c030f033ccccf303ccc00f3303cc03f3
noncomputable def c751tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c751trl c751trr
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c751t⟩
theorem c751tll_closed : every (GhostNGram.checkLocal c751M c751S 2) c751tll.values = true := by
  decide +kernel
theorem c751tlr_closed : every (GhostNGram.checkLocal c751M c751S 2) c751tlr.values = true := by
  decide +kernel
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 2) c751tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c751tll c751tlr (by decide +kernel) c751tll_closed c751tlr_closed
theorem c751trl_closed : every (GhostNGram.checkLocal c751M c751S 2) c751trl.values = true := by
  decide +kernel
theorem c751trr_closed : every (GhostNGram.checkLocal c751M c751S 2) c751trr.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 2) c751tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c751trl c751trr (by decide +kernel) c751trl_closed c751trr_closed
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 2) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 6279853217
noncomputable def c752tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc37030d00fc703f13003400f1c03c400f0000c30030300c4c0f1
noncomputable def c752tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333333003ccccec00cc33330c3380cce30308300ecc03b0cce
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c752t⟩
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tl.values = true := by
  decide +kernel
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tr.values = true := by
  decide +kernel
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 2) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 6279893217
noncomputable def c753tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0d33cc400f100c34cc31000c00c30300c4c331
noncomputable def c753tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c23330b3cc230f08c0c2cf00b3302cfc0b30c2
noncomputable def c753tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c753tll c753tlr
noncomputable def c753trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f33c30cf03330cccc0ccecff08300e0f03b0033
noncomputable def c753trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c3ccc0f30c3f0ff3c03cf0cf3c0fccc00f
noncomputable def c753tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c753trl c753trr
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53186) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c753t⟩
theorem c753tll_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tll.values = true := by
  decide +kernel
theorem c753tlr_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tlr.values = true := by
  decide +kernel
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c753tll c753tlr (by decide +kernel) c753tll_closed c753tlr_closed
theorem c753trl_closed : every (GhostNGram.checkLocal c753M c753S 2) c753trl.values = true := by
  decide +kernel
theorem c753trr_closed : every (GhostNGram.checkLocal c753M c753S 2) c753trr.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c753trl c753trr (by decide +kernel) c753trl_closed c753trr_closed
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 2) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53186) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 6279973217
noncomputable def c754tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0fd00cf4c33d03fc400f100fc4c03d0ffc033f003fc00cf0000c030f00f3c0c031
noncomputable def c754tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc00fc00cc33330cf380cce0f3383fce0c03b3002303080ffd00ff4c3fd33ff430ce
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c754t⟩
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 2) c754tl.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 2) c754tr.values = true := by
  decide +kernel
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 2) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 7687861217
noncomputable def c755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1f0c003100c303030c3031
noncomputable def c755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc0ef03800f3337ccdc0340cdc334c02
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c755t⟩
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tl.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tr.values = true := by
  decide +kernel
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 7687869217
noncomputable def c756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1f0c003100c303030c3031
noncomputable def c756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc0ef03800f300800ec334ccdf33700e
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c756t⟩
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tl.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tr.values = true := by
  decide +kernel
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 7687877217
noncomputable def c757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7c3000c303030c3031
noncomputable def c757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fc0e003cc02c334ccdf334c0e
noncomputable def c757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c757tl c757tr
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c757t⟩
theorem c757tl_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tl.values = true := by
  decide +kernel
theorem c757tr_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tr.values = true := by
  decide +kernel
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c757tl c757tr (by decide +kernel) c757tl_closed c757tr_closed
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 7687893217
noncomputable def c758tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c4c031003c4c0f100cc03330000c03030cc0c33330
noncomputable def c758tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003f300e0cc3b330e33337300200334c0cd03334300e
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c758t⟩
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 2) c758tl.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 2) c758tr.values = true := by
  decide +kernel
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 2) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 7687901217
noncomputable def c759tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x334033130cc400f10f0c0c031000c03030030c0cc31
noncomputable def c759tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3cc00f3303c030fcc308300ecf00b33020c3083c0e
noncomputable def c759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c759tl c759tr
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c759t⟩
theorem c759tl_closed : every (GhostNGram.checkLocal c759M c759S 2) c759tl.values = true := by
  decide +kernel
theorem c759tr_closed : every (GhostNGram.checkLocal c759M c759S 2) c759tr.values = true := by
  decide +kernel
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 2) c759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c759tl c759tr (by decide +kernel) c759tl_closed c759tr_closed
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 7751909217
noncomputable def c760tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300200334c0cd303c4c331003c40cf1300c73c3000cc33030000c030300f0c0cc31
noncomputable def c760tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3303cc30f3003c330e0300c0c0f0f038300ecc03b330200c083302cc30b3c0e
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c760t⟩
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tl.values = true := by
  decide +kernel
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tr.values = true := by
  decide +kernel
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 2) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 7815909217
noncomputable def c761tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcdcc008033130cc400f10f0c0c031000c03030030c0cc31
noncomputable def c761tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f30c3c0c033003ccc0fcc308300e00c0b33020c3083c0e
noncomputable def c761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c761tl c761tr
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c761t⟩
theorem c761tl_closed : every (GhostNGram.checkLocal c761M c761S 2) c761tl.values = true := by
  decide +kernel
theorem c761tr_closed : every (GhostNGram.checkLocal c761M c761S 2) c761tr.values = true := by
  decide +kernel
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 2) c761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c761tl c761tr (by decide +kernel) c761tl_closed c761tr_closed
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 7879909217
noncomputable def c762t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c03020c0380c03003c400cd000c03030300c73002
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c762t⟩
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 2) c762t.values = true := by
  decide +kernel
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 7943909217
noncomputable def c763t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3003c03030c0380c030030c00cdcc008c031000c03030003c40302
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c763t⟩
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 2) c763t.values = true := by
  decide +kernel
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 8071909217
noncomputable def c764tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300230cc400f100334c031000c030300f0c0cc31
noncomputable def c764tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30f0300cc00f3303c300e00c0b3302cc3083c0e
noncomputable def c764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c764tl c764tr
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c764t⟩
theorem c764tl_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tl.values = true := by
  decide +kernel
theorem c764tr_closed : every (GhostNGram.checkLocal c764M c764S 2) c764tr.values = true := by
  decide +kernel
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 2) c764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c764tl c764tr (by decide +kernel) c764tl_closed c764tr_closed
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 8135909217
noncomputable def c765tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3002cc008c331003c400cd000c4c031000c030300f0c0cc31
noncomputable def c765tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0f30c3c0c030003cc00fcc308300ecf0080302ccc083c0e
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c765t⟩
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 2) c765tl.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 2) c765tr.values = true := by
  decide +kernel
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 2) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 8199909217
noncomputable def c766tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00800f1003340002300c4cc31000c030300f0c0c331
noncomputable def c766tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3c0c033003ccc0f0c0383c0e00c0b3302cc3080003
noncomputable def c766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c766tl c766tr
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c766t⟩
theorem c766tl_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tl.values = true := by
  decide +kernel
theorem c766tr_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tr.values = true := by
  decide +kernel
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 2) c766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c766tl c766tr (by decide +kernel) c766tl_closed c766tr_closed
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 8263909217
noncomputable def c767tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf00800f1003373002300c4cc31000c030300f0c0c331
noncomputable def c767tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30f0300cc00f3303c3c0eccc0b30c20c0380003
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c767t⟩
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tl.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tr.values = true := by
  decide +kernel
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 2) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 8391909217
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ccc00fcc00803020c03800f1003343330000c03030300c40ccd
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 2) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 8519909217
noncomputable def c769tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf00800f1003373002300c4cc31000c030300f0c0c331
noncomputable def c769tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3cc00f0303ccc0f0c0383c0e0cc0b3302cc3080c33
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c769t⟩
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tl.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tr.values = true := by
  decide +kernel
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 2) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 8711909217
noncomputable def c770tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcd0c008c00d003c403f133034c031330c43c30000c03030003c0c331
noncomputable def c770tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3303cc30f030cc000f3003c300e0f03b3302cf0080302cc30830ce
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c770t⟩
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tl.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tr.values = true := by
  decide +kernel
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 2) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 8775909217
noncomputable def c771tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300230cc400f100334c031000c030300f0c0cc31
noncomputable def c771tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30f030ccc00f3303c300e00c0b3302cc3083c0e
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c771t⟩
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tl.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tr.values = true := by
  decide +kernel
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 2) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 8839909217
noncomputable def c772tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c0200c0800f1003373002300c4cc31000c030300f0c0c331
noncomputable def c772tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0f30c3c0c3300cccc00fcf308300e0030b30c2033083c0e
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c772t⟩
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tl.values = true := by
  decide +kernel
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tr.values = true := by
  decide +kernel
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 2) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 8903909217
noncomputable def c773tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c0200c0800f1003373002300c4cc31000c030300f0c0c331
noncomputable def c773tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3c0ff33003ccc0f030cc00f3cc308300e0f03803f3
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0ccc00), (unpackWindows 3 3 2 0x3300), c773t⟩
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tl.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tr.values = true := by
  decide +kernel
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 2) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 7751917217
noncomputable def c774tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c43c303f0c000f03c0c00c30000c0c0300c0c0cc30
noncomputable def c774tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc0d0c3c403f130037c331330c7cc3130cc400f1
noncomputable def c774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245809) c774tll c774tlr
noncomputable def c774trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc0e0c038f00e0f03b33020c3373002cf00b30c2
noncomputable def c774trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30ff303c030f30c3fc00f0c00c03033003ccc0f
noncomputable def c774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c774trl c774trr
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xf0fc300), c774t⟩
theorem c774tll_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tll.values = true := by
  decide +kernel
theorem c774tlr_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tlr.values = true := by
  decide +kernel
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245809) c774tll c774tlr (by decide +kernel) c774tll_closed c774tlr_closed
theorem c774trl_closed : every (GhostNGram.checkLocal c774M c774S 2) c774trl.values = true := by
  decide +kernel
theorem c774trr_closed : every (GhostNGram.checkLocal c774M c774S 2) c774trr.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c774trl c774trr (by decide +kernel) c774trl_closed c774trr_closed
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 2) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 7815917217
noncomputable def c775t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00fcc008300e00c0c00f1000c03030300c400cd
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c775t⟩
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 2) c775t.values = true := by
  decide +kernel
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 7879917217
noncomputable def c776t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c00c20c0380303003c400cd000c03030300c73002
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c776t⟩
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 2) c776t.values = true := by
  decide +kernel
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 7943917217
noncomputable def c777t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3003c300e00c0c00c3003c400cd000c03030300c73002
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c777t⟩
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 2) c777t.values = true := by
  decide +kernel
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 8071917217
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd330c4c331003c43c30000c03030030c0c031
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30f00c0cc00f3303c300ecf00b3302cc3083c0e
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 2) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 8135917217
noncomputable def c779tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc008c331003c400cd300c40c31000c030300f0c0cc31
noncomputable def c779tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3cc00f0303ccc0f0c0383c0e0cc0b3302cc3080303
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c779t⟩
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tl.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tr.values = true := by
  decide +kernel
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 2) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 8199917217
noncomputable def c780tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00800f1003340002300c4cc31000c030300f0c0c331
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3c03033003ccc0f0c0383c0ecf00b3302cc3080003
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c780t⟩
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 2) c780tl.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 2) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 2) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 8263917217
noncomputable def c781tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf00800f1003373002300c4cc31000c030300f0c0c331
noncomputable def c781tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30f00c0cc00f3303c0003cc308300e0f0380c03
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c781t⟩
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tl.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tr.values = true := by
  decide +kernel
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 2) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 8391917217
noncomputable def c782t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc00f00ccc0f33cc00803cd03f34300e003c43ff0300c430f0000c030300cfc000cd
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c782t⟩
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 2) c782t.values = true := by
  decide +kernel
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 8455917217
noncomputable def c783tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33430f100337c331f30c4c331003c7c0313f0c0c031030c000300c0c0f0300f0c0cc31
noncomputable def c783tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c30f00c3cc30f3303cc00ff003fcc0f3f038f00e0f03b30c2cf00b33020c0380333
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xf0fc300), c783t⟩
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tl.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tr.values = true := by
  decide +kernel
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 2) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 8519917217
noncomputable def c784tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc008c331003c400cd0f0c0c031000c03030030c0cc31
noncomputable def c784tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3cc00f3303c030f0c0383c0eccc0830c2cc3080333
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c784t⟩
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tl.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tr.values = true := by
  decide +kernel
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 2) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 8775917217
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303340cf1333c400cd300c400f1000c03030cc0c0c0f1
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c03330cccf3333cc038330e3333730020c03b330e
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 2) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 2) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 2) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 8839917217
noncomputable def c786t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c0cc20c0380333003c400cd000c03030300c73002
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c786t⟩
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 2) c786t.values = true := by
  decide +kernel
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 8903917217
noncomputable def c787t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccc00f00ccc0cf300fcc00cdcc008c031000c03030003c4300e
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c787t⟩
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 2) c787t.values = true := by
  decide +kernel
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 7687933377
noncomputable def c788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c4031c0c40f1f0c0c0c00c303030c3c0c
noncomputable def c788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03f00e303bc0ef3f4c0203f70fd33f400e
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c788t⟩
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tl.values = true := by
  decide +kernel
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tr.values = true := by
  decide +kernel
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 7687933397
noncomputable def c789t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003f30020c038000f300c400f1000c030300c03000fd
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c789t⟩
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 2) c789t.values = true := by
  decide +kernel
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 7687933577
noncomputable def c790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3dc0f4cf103c70f1f3c4c3cf0f0c3000c3030f0c3031
noncomputable def c790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00fc338ccef338c0ef03bcfdc3f4cfd30080ce
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c790t⟩
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tl.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tr.values = true := by
  decide +kernel
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 7687933597
noncomputable def c791tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303c40cf1300c4333ccccf000f10c0f03330cccc33030000c0303000cc3303c
noncomputable def c791tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333ccccf0033f330e3003cc0cfcc03b30020c0380cfd003f4c0fd333f4330e
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c791t⟩
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tl.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tr.values = true := by
  decide +kernel
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 2) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 7687941377
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f4f031003c40031000c030300c030c031
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c03c000f3003c000e0c00b3002fc008300e
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0x3c3300), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 2) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 7687941397
noncomputable def c793t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3003cf00f0c03b3002fc008000f0c0f4f031003c4300c000c03030300c400fd
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0x3c3300), c793t⟩
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 2) c793t.values = true := by
  decide +kernel
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 7687941597
noncomputable def c794tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x36c7d2749a47a5f49d2690aa7d2749a4db1f09d2691e97c2749a42a9f09d2690007d2749a4db1e0b42691e9782d09a42a9e0b426900005274180000000006000004274180001e0b42690007c2749a4
noncomputable def c794tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1a197950000000ca040004e83281db3749d32c1e9dd274cb02ab749d32c005500002812ab709d32c36cd82d0cb07a7709d32c1e9d82d0cb0000b09d32a0002d274ca82ab60b432c36cdc274cb0
noncomputable def c794tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671943848) c794tlll c794tllr
noncomputable def c794tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x19b65a13dd14ed9684f7455b65a13dd163d3684f7452f4da13dd153d3684f7440555a13dd166d8005b7053b60016dc156d8005b7054f48016dc103d2001b7052f48016dc163d2005b7040f4da13dd1
noncomputable def c794tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7a5f09d1394aa7c2744e5db1e0b41395e9782d04e52a9e0b41394007c2744e566d93a4f7453b64e93dd156d93a4f7458f4ce93dd14bd33a4f7454f4ce93dd101553a4f74400780d04e5
noncomputable def c794tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65714863569) c794tlrl c794tlrr
noncomputable def c794tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82417557) c794tll c794tlr
noncomputable def c794trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x14f4ce997ed03d33a65fb52f4ce997ed56d96865fb40555a197ed4ed96865fb59b65a197ed53d36865fb40f4da197ed4bd36865fb4aa7d2744e5001f49d1395e97d2744e5db1f49d13958f4da197ed
noncomputable def c794trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x36cdc27464e7a7709d1938aadc27464e2ab60b41939e9d8000b1a7a760b4193b6cd82d064e000b09d1438aa28000302000a00014395b64e997ed01553a65fb53b64e997ed66d93a65fb4002d27450e
noncomputable def c794trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1714982328301) c794trll c794trlr
noncomputable def c794trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4e93a3f56d9684e8fd9b65a13a3f0155684e8fd4f4da13a3f63d3684e8fd3b65a13a3f03d3684e8fc05500068170001684e8fde9d8000b5a2ab749d193b6cdd27464edb360002d692f4da13a3f
noncomputable def c794trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x56d8005a1bd9b6001686f63d2005a1bd2f4801686f53d2005a1bd3b6001686f66d93a4e8fd3b64e93a3f56d93a4e8fd8f4ce93a3f4bd33a4e8fd4f4ce93a3f01553a4e8fc0f4801686f
noncomputable def c794trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65714862655) c794trrl c794trrr
noncomputable def c794tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2103949346382) c794trl c794trr
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3764474299621) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x16a4e909d2749da1305a003400030000), (unpackWindows 17 3 5 0x6d9b2ab6f4ef6c7954f7a5e003d9b62b6c4ed802a98f4a9e94bd207a40028000), c794t⟩
theorem c794tlll_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tlll.values = true := by
  decide +kernel
theorem c794tllr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tllr.values = true := by
  decide +kernel
theorem c794tll_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671943848) c794tlll c794tllr (by decide +kernel) c794tlll_closed c794tllr_closed
theorem c794tlrl_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tlrl.values = true := by
  decide +kernel
theorem c794tlrr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tlrr.values = true := by
  decide +kernel
theorem c794tlr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65714863569) c794tlrl c794tlrr (by decide +kernel) c794tlrl_closed c794tlrr_closed
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82417557) c794tll c794tlr (by decide +kernel) c794tll_closed c794tlr_closed
theorem c794trll_closed : every (GhostNGram.checkLocal c794M c794S 2) c794trll.values = true := by
  decide +kernel
theorem c794trlr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794trlr.values = true := by
  decide +kernel
theorem c794trl_closed : every (GhostNGram.checkLocal c794M c794S 2) c794trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1714982328301) c794trll c794trlr (by decide +kernel) c794trll_closed c794trlr_closed
theorem c794trrl_closed : every (GhostNGram.checkLocal c794M c794S 2) c794trrl.values = true := by
  decide +kernel
theorem c794trrr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794trrr.values = true := by
  decide +kernel
theorem c794trr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65714862655) c794trrl c794trrr (by decide +kernel) c794trrl_closed c794trrr_closed
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2103949346382) c794trl c794trr (by decide +kernel) c794trl_closed c794trr_closed
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 2) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3764474299621) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 7687949217
noncomputable def c795tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7c3000c303030c3031
noncomputable def c795tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fc0e003cc02c3f4cfdf3f4c0e
noncomputable def c795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c795tl c795tr
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c795t⟩
theorem c795tl_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tl.values = true := by
  decide +kernel
theorem c795tr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tr.values = true := by
  decide +kernel
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c795tl c795tr (by decide +kernel) c795tl_closed c795tr_closed
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 7687957357
noncomputable def c796t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00f0c03c300e0c00b30020003cc031003c4000c000c03030000c400fd
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c796t⟩
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 2) c796t.values = true := by
  decide +kernel
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 7687973217
noncomputable def c797tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff10ffc0c031003c433f0000c0303000fc00ff0
noncomputable def c797tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f0c03833ce0ff38cffd303f4c3fd03ff73002
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c797t⟩
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 2) c797tl.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 2) c797tr.values = true := by
  decide +kernel
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 2) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 7687981217
noncomputable def c798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfdffc703dcfc7cf10fc4ff1c3c703103c4c3000c3030f0c0cf1
noncomputable def c798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fff3800ff33bc0e3338fce3008ffdfff43fd33f7cfdcff4c0e
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c798t⟩
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tl.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tr.values = true := by
  decide +kernel
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 7751989217
noncomputable def c799tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fdcc0080ff133cc400f1003f403f0300c40c30000c030300f0c0cc31
noncomputable def c799tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3ccf0f03c0cc00f3303c300e0f03833c2cfc0803c2ccf0833ce
noncomputable def c799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c799tl c799tr
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c799t⟩
theorem c799tl_closed : every (GhostNGram.checkLocal c799M c799S 2) c799tl.values = true := by
  decide +kernel
theorem c799tr_closed : every (GhostNGram.checkLocal c799M c799S 2) c799tr.values = true := by
  decide +kernel
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 2) c799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c799tl c799tr (by decide +kernel) c799tl_closed c799tr_closed
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 7815989217
noncomputable def c800tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfdcc008c03d003c403f1330f4c031330c40c30000c030300f0c0c331
noncomputable def c800tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc30f03c0cc00f3303c300e0f03b30c2ccc0830c200f0830ce
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0ccc00), (unpackWindows 3 3 2 0x3300), c800t⟩
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tl.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tr.values = true := by
  decide +kernel
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 2) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 7879989217
noncomputable def c801t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c03c20c0380f03003c400fd000c03030300c73002
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c801t⟩
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 2) c801t.values = true := by
  decide +kernel
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 7943989217
noncomputable def c802tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33133cc40330300c4cc31030c03c30000c03030cc0c33c30
noncomputable def c802tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc08c0fdcc00b3c02300f4cc3d303c40cf130fc400fd
noncomputable def c802tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c802tll c802tlr
noncomputable def c802trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3b300e0f03b3c0e0cf0b33c20c30b30c200f08300e
noncomputable def c802trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc30f03c3ccf0f3003ccc0fcc3380f0300f0c030f
noncomputable def c802tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c802trl c802trr
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 4 3 2 0xcc3300), c802t⟩
theorem c802tll_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tll.values = true := by
  decide +kernel
theorem c802tlr_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tlr.values = true := by
  decide +kernel
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c802tll c802tlr (by decide +kernel) c802tll_closed c802tlr_closed
theorem c802trl_closed : every (GhostNGram.checkLocal c802M c802S 2) c802trl.values = true := by
  decide +kernel
theorem c802trr_closed : every (GhostNGram.checkLocal c802M c802S 2) c802trr.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c802trl c802trr (by decide +kernel) c802trl_closed c802trr_closed
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 2) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 8071989217
noncomputable def c803tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc008cf31003c400fd0f0c0c031000c03030030c0cc31
noncomputable def c803tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0f03c0cc00f3303c300ecfc0803c2ccf083c0e
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c803t⟩
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 2) c803tl.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 2) c803tr.values = true := by
  decide +kernel
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 2) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 8135989217
noncomputable def c804tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33002cf008cf31003c400fd300c40c31000c030300f0c0cc31
noncomputable def c804tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c3cc00f0303ccc0f0c0383c0ecfc0803c2ccf080f03
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16130) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c804t⟩
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tl.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tr.values = true := by
  decide +kernel
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 2) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16130) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 8199989217
noncomputable def c805tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330020300800f1003f40002300c4cc31000c030300f0c0cf31
noncomputable def c805tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c3c0f033003ccc0f0c0383c0ecfc0803c2ccf080003
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c805t⟩
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 2) c805tl.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 2) c805tr.values = true := by
  decide +kernel
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 2) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 8263989217
noncomputable def c806tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf00800f1003f73002300c4cc31000c030300f0c0cf31
noncomputable def c806tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c3c0f033003ccc0f0f038000300f0b33c20c0380c03
noncomputable def c806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c806tl c806tr
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c806t⟩
theorem c806tl_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tl.values = true := by
  decide +kernel
theorem c806tr_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tr.values = true := by
  decide +kernel
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 2) c806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c806tl c806tr (by decide +kernel) c806tl_closed c806tr_closed
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 8391989217
noncomputable def c807t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cccc00f03f0b300200f08300e003f4c031003c433f0000c030300ffc00ffd
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c807t⟩
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 2) c807t.values = true := by
  decide +kernel
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 8519989217
noncomputable def c808tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33002cf008cf31003c400fd0f0c0c031000c03030030c0cc31
noncomputable def c808tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c3cc00f3303c0f0f0c0383c0e00f0833c2ccf080f33
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c808t⟩
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tl.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tr.values = true := by
  decide +kernel
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 2) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 8711989217
noncomputable def c809tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf31300c4cc3130cc43c30000c03030030c00cf0
noncomputable def c809tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf00800fdcc008c33d00fc4c03d330f4cf3d
noncomputable def c809tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c809tll c809tlr
noncomputable def c809trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03803c2ccf083cc2cfc0830c2cc30b3cc2
noncomputable def c809trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c3c030f30c3cc00f0c3383cce03ccccc0f
noncomputable def c809tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c809trl c809trr
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c809t⟩
theorem c809tll_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tll.values = true := by
  decide +kernel
theorem c809tlr_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tlr.values = true := by
  decide +kernel
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c809tll c809tlr (by decide +kernel) c809tll_closed c809tlr_closed
theorem c809trl_closed : every (GhostNGram.checkLocal c809M c809S 2) c809trl.values = true := by
  decide +kernel
theorem c809trr_closed : every (GhostNGram.checkLocal c809M c809S 2) c809trr.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c809trl c809trr (by decide +kernel) c809trl_closed c809trr_closed
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 2) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 8775989217
noncomputable def c810tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc4c031330c4c331030c03c30000c03030cc0c33c30
noncomputable def c810tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c02003f4c0fdcc008c03d303c40cf130fc4cc3d
noncomputable def c810tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c810tll c810tlr
noncomputable def c810trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf038300ecc0383c0e00f0833c2cfc0830c2cc30b33c2
noncomputable def c810trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0f00c3cc30f03c3cc00f0fc3b30ce03ccccc0f
noncomputable def c810tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c810trl c810trr
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 4 3 2 0xcc3300), c810t⟩
theorem c810tll_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tll.values = true := by
  decide +kernel
theorem c810tlr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tlr.values = true := by
  decide +kernel
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c810tll c810tlr (by decide +kernel) c810tll_closed c810tlr_closed
theorem c810trl_closed : every (GhostNGram.checkLocal c810M c810S 2) c810trl.values = true := by
  decide +kernel
theorem c810trr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810trr.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c810trl c810trr (by decide +kernel) c810trl_closed c810trr_closed
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 2) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 8839989217
noncomputable def c811t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccc00f00f08300e00ccc00fdcc008c031000c03030003c40cc2
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c811t⟩
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 2) c811t.values = true := by
  decide +kernel
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 8903989217
noncomputable def c812t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33003c0cf30c0380f3300fcc00fdcc008c031000c03030003c403c2
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c812t⟩
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 2) c812t.values = true := by
  decide +kernel
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 7815997217
noncomputable def c813t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00fcc008300e00f0c00f1000c03030300c400fd
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c813t⟩
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 2) c813t.values = true := by
  decide +kernel
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 7879997217
noncomputable def c814t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3003c03c30003c00ce00038300e0030c3002000f400fd300c400300c0c00031003c73002
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c814t⟩
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 2) c814t.values = true := by
  decide +kernel
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 7943997217
noncomputable def c815tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303f40cfd333c4c0f1033c400fd300c43330cccc33030000c0303000cc000f1
noncomputable def c815tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf3333c00cfccf0cc00f3033f330e00f0f300ecc008300e0cc3833c3
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c815t⟩
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tl.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tr.values = true := by
  decide +kernel
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 2) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 8135997217
noncomputable def c816tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfdcc0080f3133cc400f10f0c0c031000c03030030c0cc31
noncomputable def c816tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c3cc00f3303c0f0f0c0383c0ecfc0833c2ccf0803c3
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c816t⟩
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tl.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tr.values = true := by
  decide +kernel
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 2) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 8199997217
noncomputable def c817tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33002cf00800f1003f40002300c4cc31000c030300f0c0cf31
noncomputable def c817tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c3c03c33003ccc0f0f0380003cfc0b33c20c0380c03
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c817t⟩
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tl.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tr.values = true := by
  decide +kernel
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 2) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 8263997217
noncomputable def c818tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf00800f1003f73002300c4cc31000c030300f0c0cf31
noncomputable def c818tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c3c03c33003ccc0f0000c0c03ccf08300e0f0380f03
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c818t⟩
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tl.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tr.values = true := by
  decide +kernel
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 2) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 8519997217
noncomputable def c819tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19fcdf70bc867f20a42f225fc8290bc802737dc2f20002df70bb0000000006000005f7c180000a0342ec009c8290bc8
noncomputable def c819tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3f990014fc14e64001bf07f990006fc14e640053f040001a1779501580000a0400000032810001be0ca040006e17795
noncomputable def c819tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2610500668360) c819tlll c819tllr
noncomputable def c819tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19f95f705dd67e40a417765f902905dd02657dc17765f900d05ddfe650beff0409900d05dd67e4034177409902905dd
noncomputable def c819tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2b0a0000c0b32fee17de501590beffc4004ee17de50013485f794acfd217de5ccbf485f794acfee17de5
noncomputable def c819tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2609561142749) c819tlrl c819tlrr
noncomputable def c819tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1346810920897) c819tll c819tlr
noncomputable def c819trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9cdf7092e02720a424b99fc829092e97f20a424b99fc80d092e000b7df183b32f8000a1a027203424ba5fc80d092e
noncomputable def c819trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x332fd21796e2b3e685e5bb32f9a1796e2b3f485e5b8004ee1793e97f37dc24b80049a1793e0013485e4fb32f8000a52
noncomputable def c819trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1785866946862) c819trll c819trlr
noncomputable def c819trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xacfd20bccb2b3e682f32f32f9a0bccb0013482f32c00042fbe27ccbfb85e5b800042ef4830158001a05c0049a0bccb
noncomputable def c819trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfe650bee1fc05642fb87f4e650bee1fd399001487f0013b82f32cacfee0bccbccbfb82f32ff99001487f
noncomputable def c819trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3517530029259) c819trrl c819trrr
noncomputable def c819tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 743010564462) c819trl c819trr
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090190) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x17df217dee17a42e685c00a5f70052003400030000), (unpackWindows 11 3 5 0x1997cacfcbf967f204e7f992732015800240028000), c819t⟩
theorem c819tlll_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tlll.values = true := by
  decide +kernel
theorem c819tllr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tllr.values = true := by
  decide +kernel
theorem c819tll_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2610500668360) c819tlll c819tllr (by decide +kernel) c819tlll_closed c819tllr_closed
theorem c819tlrl_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tlrl.values = true := by
  decide +kernel
theorem c819tlrr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tlrr.values = true := by
  decide +kernel
theorem c819tlr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2609561142749) c819tlrl c819tlrr (by decide +kernel) c819tlrl_closed c819tlrr_closed
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1346810920897) c819tll c819tlr (by decide +kernel) c819tll_closed c819tlr_closed
theorem c819trll_closed : every (GhostNGram.checkLocal c819M c819S 2) c819trll.values = true := by
  decide +kernel
theorem c819trlr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819trlr.values = true := by
  decide +kernel
theorem c819trl_closed : every (GhostNGram.checkLocal c819M c819S 2) c819trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1785866946862) c819trll c819trlr (by decide +kernel) c819trll_closed c819trlr_closed
theorem c819trrl_closed : every (GhostNGram.checkLocal c819M c819S 2) c819trrl.values = true := by
  decide +kernel
theorem c819trrr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819trrr.values = true := by
  decide +kernel
theorem c819trr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3517530029259) c819trrl c819trrr (by decide +kernel) c819trrl_closed c819trrr_closed
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 743010564462) c819trl c819trr (by decide +kernel) c819trl_closed c819trr_closed
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 2) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090190) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 8775997217
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffd003f4c0fd30ff400f1000c03030300c40ff1
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f0cfcc0ff30ffcc3fcecc008300e0cf3803f3
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 2) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 8839997217
noncomputable def c821t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33003c033303f08300e03ccc00fdcc008c031000c03030003c40cc2
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c821t⟩
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 2) c821t.values = true := by
  decide +kernel
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 8903997217
noncomputable def c822t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c300e00fcc0ff3003c400fd000c03030300c73002
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c822t⟩
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 2) c822t.values = true := by
  decide +kernel
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 9351869217
noncomputable def c823t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003c300f3c008300e0000c000d000083031000c0c031003c73002
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c823t⟩
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 2) c823t.values = true := by
  decide +kernel
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 9991869217
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3403f100034c00d300c43031000c000f00c3c000f1
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c0033300ccc00f0c03800cec000b30023c00830ce
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 2) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 8967893217
noncomputable def c825t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03cf0020c038c00f003c4000d000c0c0310c0c73002
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c825t⟩
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 2) c825t.values = true := by
  decide +kernel
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 9351909217
noncomputable def c826t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003c300f3c008300e0000c000d000083031000c0c031003c73002
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c826t⟩
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 2) c826t.values = true := by
  decide +kernel
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 9991909217
noncomputable def c827tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00d003c403f100034c031000c000f0000c43031
noncomputable def c827tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f000cc000f3003c300e0c00b30023c00830ce
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c827t⟩
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tl.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tr.values = true := by
  decide +kernel
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 2) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 9351917217
noncomputable def c828t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00f0c03cf0020c0380003003c4000d000c0c0310c0c73002
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c828t⟩
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 2) c828t.values = true := by
  decide +kernel
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 8967973217
noncomputable def c829tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3d300f403f10c0c400f103fc40ff00ffc030f0000c000f00cfc0c031
noncomputable def c829tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003c300f0c33833ce0ff3b30023c0080ffd00ff4c3fd33ff4300e
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c829t⟩
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tl.values = true := by
  decide +kernel
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tr.values = true := by
  decide +kernel
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 2) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
