import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c830M : Machine 4 := unpackMachine4 9351989217
noncomputable def c830tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c00b3c02003c4003dcc008cc310f0c4c031000c00c300c0c4c331
noncomputable def c830tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03cc30f3003c300f3303c300e0f03800c2ccc08f302cc3080303
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64514) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c830t⟩
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tl.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tr.values = true := by
  decide +kernel
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 2) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64514) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 9991989217
noncomputable def c831tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4cc310f0c4c331300c43031000c00cf0000c40c31
noncomputable def c831tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f008f0020f00b3c0230cf43002000f4c03d330f73002
noncomputable def c831tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c831tll c831tlr
noncomputable def c831trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33b3cc20c0383c0e0c30b30c2ccc08f302003083cc2
noncomputable def c831trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30f3303c3c0f00c3c300f00ccc000f3003c0c0f
noncomputable def c831tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c831trl c831trr
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c831t⟩
theorem c831tll_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tll.values = true := by
  decide +kernel
theorem c831tlr_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tlr.values = true := by
  decide +kernel
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c831tll c831tlr (by decide +kernel) c831tll_closed c831tlr_closed
theorem c831trl_closed : every (GhostNGram.checkLocal c831M c831S 2) c831trl.values = true := by
  decide +kernel
theorem c831trr_closed : every (GhostNGram.checkLocal c831M c831S 2) c831trr.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c831trl c831trr (by decide +kernel) c831trl_closed c831trr_closed
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 2) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 10631845217
noncomputable def c832t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c300e0000c000f000083002000c0c031003c73002
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c832t⟩
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 2) c832t.values = true := by
  decide +kernel
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 10695845217
noncomputable def c833t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3003f30020c0380003003c40002000c00031300c43002
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c833t⟩
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 2) c833t.values = true := by
  decide +kernel
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 10951893217
noncomputable def c834tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x334c0f1033c4c031000c0303000cc000f1
noncomputable def c834tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c00330003f300e0c00b30020c038330e
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c834t⟩
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 2) c834tl.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 2) c834tr.values = true := by
  decide +kernel
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 2) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 10951973217
noncomputable def c835tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd303f4c031003c40ff10cfc00ff0000c0303000fc03ff0
noncomputable def c835tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3003c33ce0ff3800330c00b300203ff4cffd00008300e
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c835t⟩
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 2) c835tl.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 2) c835tr.values = true := by
  decide +kernel
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 2) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 11271853217
noncomputable def c836tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30034c0f100fc4c031000c30030003c000f1
noncomputable def c836tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c00330003f300e0c00b30020c03830ce
noncomputable def c836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c836tl c836tr
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c836t⟩
theorem c836tl_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tl.values = true := by
  decide +kernel
theorem c836tr_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tr.values = true := by
  decide +kernel
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 2) c836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c836tl c836tr (by decide +kernel) c836tl_closed c836tr_closed
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 11271869217
noncomputable def c837tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x8000d3003403cd300c400f1000c000f00c3c003f1
noncomputable def c837tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f000ccc0330003c00ce0c00b30020c03830ce
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c837t⟩
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 2) c837tl.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 2) c837tr.values = true := by
  decide +kernel
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 2) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 11271877217
noncomputable def c838tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4c031f00c7c0f0000c000f0303c00031
noncomputable def c838tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc00800020c008c00d0cfc4f3f1fcfc7c00d
noncomputable def c838tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c838tll c838tlr
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc03c300f3c03cc00fc00cc000ff003ff0ce0c338f0ce3c03bf00200038300efc0380033
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c838t⟩
theorem c838tll_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tll.values = true := by
  decide +kernel
theorem c838tlr_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tlr.values = true := by
  decide +kernel
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c838tll c838tlr (by decide +kernel) c838tll_closed c838tlr_closed
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 2) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 11271893217
noncomputable def c839tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031330c43330cccc000f00f0c33c30000c03030cc0c00330
noncomputable def c839tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30334cc0d30c3400cd333c403f1003c4c0f1033c4c00d
noncomputable def c839tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c839tll c839tlr
noncomputable def c839trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300ecc03b3302cc30b3cc2cc0083c023333400020c00b3c02
noncomputable def c839trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3c000f3003ccc0f0c3383ccecf038330eccc380033
noncomputable def c839tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c839trl c839trr
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c839t⟩
theorem c839tll_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tll.values = true := by
  decide +kernel
theorem c839tlr_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tlr.values = true := by
  decide +kernel
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c839tll c839tlr (by decide +kernel) c839tll_closed c839tlr_closed
theorem c839trl_closed : every (GhostNGram.checkLocal c839M c839S 2) c839trl.values = true := by
  decide +kernel
theorem c839trr_closed : every (GhostNGram.checkLocal c839M c839S 2) c839trr.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c839trl c839trr (by decide +kernel) c839trl_closed c839trr_closed
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 2) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 11271901217
noncomputable def c840tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x2003c403f130034c031000c000f0000c43031
noncomputable def c840tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f000cc000f3003c300ecc008f0020003830ce
noncomputable def c840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c840tl c840tr
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c840t⟩
theorem c840tl_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tl.values = true := by
  decide +kernel
theorem c840tr_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tr.values = true := by
  decide +kernel
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 2) c840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c840tl c840tr (by decide +kernel) c840tl_closed c840tr_closed
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 11271909217
noncomputable def c841t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc00f0c33b30020c03800330000803f130034c031000c000f0003c43002
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c841t⟩
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 2) c841t.values = true := by
  decide +kernel
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 11271949217
noncomputable def c842t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc00f0c33b30020c03800330000803f1300f4c031000c000f0003c43002
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c842t⟩
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 2) c842t.values = true := by
  decide +kernel
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 11271973217
noncomputable def c843tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fd00ff40ff1003c403f1300f40ff00ffc030f0000c000f00cfc0c031
noncomputable def c843tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc00f0cf383fce000cf30020c038000203ff4cffd0c00830ce
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c843t⟩
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tl.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tr.values = true := by
  decide +kernel
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 2) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 11271981217
noncomputable def c844tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x20c00830f100fc4c03d300c7c031000c000f0000c400f1
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c000f3003fc00f3c03830ce3c008000e0c0380033
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xf0fc300), c844t⟩
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 2) c844tl.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 2) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 2) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 11271989217
noncomputable def c845tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33002030080002300f4cc3d0c008c331003c4c031000c000f0330c403f1
noncomputable def c845tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f30c3cc00f000cc000f3303c300e0f03830c2cf00b3302cc30830ce
noncomputable def c845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c845tl c845tr
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c845t⟩
theorem c845tl_closed : every (GhostNGram.checkLocal c845M c845S 2) c845tl.values = true := by
  decide +kernel
theorem c845tr_closed : every (GhostNGram.checkLocal c845M c845S 2) c845tr.values = true := by
  decide +kernel
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 2) c845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c845tl c845tr (by decide +kernel) c845tl_closed c845tr_closed
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 11335845217
noncomputable def c846t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c300e000cc000f000083002000c0c031003c73002
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c846t⟩
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 2) c846t.values = true := by
  decide +kernel
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 11399845217
noncomputable def c847t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3003c003303308300e00ccc3002cc00800f1000c0c0310000800c2
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c847t⟩
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 2) c847t.values = true := by
  decide +kernel
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 11463845217
noncomputable def c848t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3003c03f3000cc00f303fcc3002cc00800f1000c0c03100008300e
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c848t⟩
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 2) c848t.values = true := by
  decide +kernel
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 11911845237
noncomputable def c849t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c300e0c00c00f1000c0000c300c73002
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c849t⟩
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 2) c849t.values = true := by
  decide +kernel
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 11911845257
noncomputable def c850t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc00f0c03800030c00c00f10c0080031000c0000c300c73002
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c850t⟩
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 2) c850t.values = true := by
  decide +kernel
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 11911845277
noncomputable def c851t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c300e0000c3003003c40002000c0000c300c73002
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c851t⟩
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 2) c851t.values = true := by
  decide +kernel
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 11911845297
noncomputable def c852t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f0c03800030c00c00f1000c0000c300c73002
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c852t⟩
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 2) c852t.values = true := by
  decide +kernel
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 11911845337
noncomputable def c853t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c300e0c00c00f1000c0000c300c73002
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c853t⟩
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 2) c853t.values = true := by
  decide +kernel
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 11911845357
noncomputable def c854t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc00f0c03800030c00c00f10c0080031000c0000c300c73002
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c854t⟩
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 2) c854t.values = true := by
  decide +kernel
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 11911845377
noncomputable def c855t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c300e0000c3003003c40002000c0000c300c73002
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c855t⟩
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 2) c855t.values = true := by
  decide +kernel
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 11911845397
noncomputable def c856t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f0c03800030c00c00f1000c0000c300c73002
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c856t⟩
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 2) c856t.values = true := by
  decide +kernel
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 11911845457
noncomputable def c857t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00f0c03c30030c03800030003c00f1cc008c031000c0003c0c0c4f002
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c857t⟩
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 2) c857t.values = true := by
  decide +kernel
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 11911845477
noncomputable def c858t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3003c300e0000c3003003c43002000c0003c300c73002
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c858t⟩
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 2) c858t.values = true := by
  decide +kernel
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 11911845497
noncomputable def c859t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c300e0c00c00f1000c0003c300c73002
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c859t⟩
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 2) c859t.values = true := by
  decide +kernel
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 11911845557
noncomputable def c860t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c300e0c00c00f1000c0003c300c73002
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c860t⟩
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 2) c860t.values = true := by
  decide +kernel
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 11911845577
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc0800f1cc00b3c02300c4cc31000c00c30000f0c331
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30f00c0cc00f3303c3003cc308300e0f0383c03
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 2) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 11911845597
noncomputable def c862tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c73002003c4c0f1033c4033c30cf0003c000c00330300f0c031
noncomputable def c862tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf30cc00fcc30c0cc30f30f30030030f330ecc038330e0c00c30c3
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c862t⟩
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tl.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tr.values = true := by
  decide +kernel
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 2) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 11975893217
noncomputable def c863t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c300e0c00c000d000c0c031003c73002
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c863t⟩
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 2) c863t.values = true := by
  decide +kernel
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 11975973217
noncomputable def c864tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf4c03d003c403f103fc40ff00ffc030f0000c000f00cfc0c031
noncomputable def c864tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30033003c30ce0cf383fce33ff7300200ff4c3fd03ff4300e
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c864t⟩
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 2) c864tl.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 2) c864tr.values = true := by
  decide +kernel
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 2) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 12551845237
noncomputable def c865t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00fcc008300e0c0ccc031000c0000c0033000f1
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c865t⟩
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 2) c865t.values = true := by
  decide +kernel
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 12551845477
noncomputable def c866t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c300e0c0cc00f1000c000fc300c73002
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c866t⟩
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 2) c866t.values = true := by
  decide +kernel
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 12615893217
noncomputable def c867tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x334c0f1033c4ccf1cccc0c031000c003300ccc000f1
noncomputable def c867tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003f330e0c0cf30330c03b300e03334cccdcc008330e
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c867t⟩
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 2) c867tl.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 2) c867tr.values = true := by
  decide +kernel
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 2) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 12615973217
noncomputable def c868tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfd300c400f103fc40ff0000c003f00cfc03ff0
noncomputable def c868tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f0cf383fce0c0cf300230ff40ffd33ff4300e
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c868t⟩
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tl.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tr.values = true := by
  decide +kernel
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 2) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 12679853217
noncomputable def c869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x308c023c0830d003700dcc343f103c70f1c0c40300cc00f0ccc73f1
noncomputable def c869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3f00f0c3cf330ccf333003f03333380330338cc23038f0ec338c33
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c869t⟩
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tl.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tr.values = true := by
  decide +kernel
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 12679893217
noncomputable def c870t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f0c03800ce0c0cc000d000c0c031003c73002
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c870t⟩
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 2) c870t.values = true := by
  decide +kernel
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 12679973217
noncomputable def c871tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf4c03d003c403f103fc40ff00ffc030f0000c000f00cfc0c031
noncomputable def c871tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ccc00f0c33833ce0ff3b30020c0380ffd00ff4c3fd33ff400ce
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c871t⟩
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 2) c871tl.values = true := by
  decide +kernel
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 2) c871tr.values = true := by
  decide +kernel
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 2) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 14087893217
noncomputable def c872tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1300c400f1303c43330000c3303000cc33330
noncomputable def c872tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03fcc038330eccc3b3002303340ccd33334300e
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c872t⟩
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tl.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tr.values = true := by
  decide +kernel
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 2) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 14471909217
noncomputable def c873tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc33f30cc3c33cf00ccc33330000c33030cf0c03f30
noncomputable def c873tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cd303340ccd33334cf31300c4cc3130cc400f1
noncomputable def c873tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c873tll c873tlr
noncomputable def c873trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc20fc0b3f02cc3083302cc00b3c0200c0b3302
noncomputable def c873trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f030fccc3f30cfc0c03cff08300e0f038c03f
noncomputable def c873tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c873trl c873trr
noncomputable def c873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c873tl c873tr
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c873t⟩
theorem c873tll_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tll.values = true := by
  decide +kernel
theorem c873tlr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tlr.values = true := by
  decide +kernel
theorem c873tl_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c873tll c873tlr (by decide +kernel) c873tll_closed c873tlr_closed
theorem c873trl_closed : every (GhostNGram.checkLocal c873M c873S 2) c873trl.values = true := by
  decide +kernel
theorem c873trr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873trr.values = true := by
  decide +kernel
theorem c873tr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c873trl c873trr (by decide +kernel) c873trl_closed c873trr_closed
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 2) c873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c873tl c873tr (by decide +kernel) c873tl_closed c873tr_closed
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c954M : Machine 4 := unpackMachine4 20743917217
noncomputable def c954tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x64573854014a000005010000000031404075800685b480000000000c0000050064572800020644d6d21d75800685b48
noncomputable def c954tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x74644d29b85285000006020001400002839d75d1a16dd6101d28019178d4001d1a16dd6101d74685b7585d74a00019e85
noncomputable def c954tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1154932001) c954tll c954tlr
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1d60019149ec021200644d5f75d60000649ec00081915d23b75d74019e60ac001d1917982b758480006851dd6120000141b0000115ce200c014a00019117494200000200dd75d00684a6e208200000200d420800000803612500000200c075d0067982b
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 8096020187758) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x684645700644644d000180000), (unpackWindows 14 3 6 0x75d74075d00075d75801d61849475848014a494214208208200008000140000), c954t⟩
theorem c954tll_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tll.values = true := by
  decide +kernel
theorem c954tlr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tlr.values = true := by
  decide +kernel
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1154932001) c954tll c954tlr (by decide +kernel) c954tll_closed c954tlr_closed
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 2) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 8096020187758) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 20871917217
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cd330c4cf31003c43cf0000c00c300c3c0c031
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f03c0cc03f330fc300ecf00b3f02ccf083c0e
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 2) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 2) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 2) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 20935917217
noncomputable def c956tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf31300c40c31330c43cf0000c000f00c3c00031
noncomputable def c956tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc00803cd0c008cc0d00fc4000d30034cf0d
noncomputable def c956tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c956tll c956tlr
noncomputable def c956trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3383c0e0c33b33c2cf0083f02cfc08300e
noncomputable def c956trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cfc0c3f330fc003f0c00c3c0303c0cc03f
noncomputable def c956tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c956trl c956trr
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c956t⟩
theorem c956tll_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tll.values = true := by
  decide +kernel
theorem c956tlr_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tlr.values = true := by
  decide +kernel
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c956tll c956tlr (by decide +kernel) c956tll_closed c956tlr_closed
theorem c956trl_closed : every (GhostNGram.checkLocal c956M c956S 2) c956trl.values = true := by
  decide +kernel
theorem c956trr_closed : every (GhostNGram.checkLocal c956M c956S 2) c956trr.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c956trl c956trr (by decide +kernel) c956trl_closed c956trr_closed
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 2) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 20999917217
noncomputable def c957tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00800f100f340002300c4cc31000c030f00f3c0cf31
noncomputable def c957tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cfc0f03300fccc3f0c0383c0ecf00b3f02ccf080003
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c957t⟩
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tl.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tr.values = true := by
  decide +kernel
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 2) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 21063917217
noncomputable def c958tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf00800f100f373002300c4cc31000c030f00f3c0cf31
noncomputable def c958tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f03c0cc03f330fc0003ccf08300e0f0380c03
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c958t⟩
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tl.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tr.values = true := by
  decide +kernel
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 2) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 21191917217
noncomputable def c959t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccc03f03f3730020c038c031003c433f0000c030f00ffc003cd
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c959t⟩
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 2) c959t.values = true := by
  decide +kernel
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 21575917217
noncomputable def c960tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf1333c400f130cc4cf31303c73cf0300c730f0000c030f00f3c0cc31
noncomputable def c960tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c02ccc08c3cd3333403cdcc00800cd30334c30d30034cc0d33c340ccd
noncomputable def c960tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c960tll c960tlr
noncomputable def c960trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330cecf3383f0e0cc3b330ecfc3b300e0f03b33c2cc30b3cc20c03b3c0e
noncomputable def c960trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33f33cfcc03f0fccf3f33330fc3333ccccf3c33cc0cc3c3300ccc0f33
noncomputable def c960tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c960trl c960trr
noncomputable def c960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c960tl c960tr
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c960t⟩
theorem c960tll_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tll.values = true := by
  decide +kernel
theorem c960tlr_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tlr.values = true := by
  decide +kernel
theorem c960tl_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c960tll c960tlr (by decide +kernel) c960tll_closed c960tlr_closed
theorem c960trl_closed : every (GhostNGram.checkLocal c960M c960S 2) c960trl.values = true := by
  decide +kernel
theorem c960trr_closed : every (GhostNGram.checkLocal c960M c960S 2) c960trr.values = true := by
  decide +kernel
theorem c960tr_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c960trl c960trr (by decide +kernel) c960trl_closed c960trr_closed
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 2) c960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c960tl c960tr (by decide +kernel) c960tl_closed c960tr_closed
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 21639917217
noncomputable def c961t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33300fc0cc20c0380333003c403cd000c030f0300c73002
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c961t⟩
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 2) c961t.values = true := by
  decide +kernel
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 21703917217
noncomputable def c962t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccc03f03ccc0cf300fcc03cdcc008c031000c030f0003c4300e
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c962t⟩
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 2) c962t.values = true := by
  decide +kernel
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 20487933297
noncomputable def c963t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f00ff730020c038c031000c030f00c33000f1
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c963t⟩
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 2) c963t.values = true := by
  decide +kernel
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 20487933377
noncomputable def c964tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccf3c0c0c33330f000c0c3003c0cf0
noncomputable def c964tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f4ff1ffc43f1c0c40f1c3c73f1
noncomputable def c964tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c964tll c964tlr
noncomputable def c964trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc038c020038ffdc3f43fdcff7ffd
noncomputable def c964trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcce00fff0e0c3b30e3c38cce
noncomputable def c964tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c964trl c964trr
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c964t⟩
theorem c964tll_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tll.values = true := by
  decide +kernel
theorem c964tlr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tlr.values = true := by
  decide +kernel
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c964tll c964tlr (by decide +kernel) c964tll_closed c964tlr_closed
theorem c964trl_closed : every (GhostNGram.checkLocal c964M c964S 1) c964trl.values = true := by
  decide +kernel
theorem c964trr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964trr.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c964trl c964trr (by decide +kernel) c964trl_closed c964trr_closed
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 20487933397
noncomputable def c965tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ccc300c730cccc03030cc0f3300cf00f3c030f0000c33030cc3c33cf0
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f30cfc3cce0c03830ce300fc03fd30ff4c33d00fc4c03d303f73002
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c965t⟩
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tl.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 2) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 20487933497
noncomputable def c966t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0ff30020c038c03f300c400f1000c030f00c3f003fd
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c966t⟩
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 2) c966t.values = true := by
  decide +kernel
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 20487933577
noncomputable def c967tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf3c0c3c33f30f000c0c3003c0cf0
noncomputable def c967tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f7ff100f73f103c70f10fc4ff1
noncomputable def c967tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c967tll c967tlr
noncomputable def c967trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x338c023038ffdc3f43fdcff7ffd
noncomputable def c967trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fffce00ff3ce333bcce0f38fce
noncomputable def c967tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c967trl c967trr
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c967t⟩
theorem c967tll_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tll.values = true := by
  decide +kernel
theorem c967tlr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tlr.values = true := by
  decide +kernel
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c967tll c967tlr (by decide +kernel) c967tll_closed c967tlr_closed
theorem c967trl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967trl.values = true := by
  decide +kernel
theorem c967trr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967trr.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c967trl c967trr (by decide +kernel) c967trl_closed c967trr_closed
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 20487933597
noncomputable def c968tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff1300c400f10fff033fcccff33ffc0c3f03ff0cc0f033f0000c030f003fc330fc
noncomputable def c968tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff00ffcc03f303fcc3ff0cf3b30020c0380ffd00ff4c3fd33ff43fce
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c968t⟩
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tl.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tr.values = true := by
  decide +kernel
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 2) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 20487941377
noncomputable def c969tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031fc0c730cc3c333f0cc3c3c3f0f0000c030f0cc3c030cc
noncomputable def c969tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff730fd3c3f7f0fd3c0f7f03dc03c4c0f1f03c430fd
noncomputable def c969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c969tll c969tlr
noncomputable def c969trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300e00c3b3002fc008300eccff4f3fd30ff7c3fd0cff7f3fd
noncomputable def c969trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0fcc03ff00fcf03fccc38f30e30c3bc30e0cc3bf30e
noncomputable def c969tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197390) c969trl c969trr
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c969t⟩
theorem c969tll_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tll.values = true := by
  decide +kernel
theorem c969tlr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tlr.values = true := by
  decide +kernel
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c969tll c969tlr (by decide +kernel) c969tll_closed c969tlr_closed
theorem c969trl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trl.values = true := by
  decide +kernel
theorem c969trr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trr.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197390) c969trl c969trr (by decide +kernel) c969trl_closed c969trr_closed
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 2) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 20487941577
noncomputable def c970tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c7f0313c3f3f0fc300c7f0f00c3f330f0000c030f03c3c330fc
noncomputable def c970tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fdcc3f700fd303f7c0fd3c0f7f03dc03c4303dcc0f400fd
noncomputable def c970tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c970tll c970tlr
noncomputable def c970trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc008300e3cff7f3fdcc00bc3fd0cff703fdfc3f403fd30ff733fd
noncomputable def c970trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03ffc0fff3ce300ffc03f0cf3b33cec0f38c3cef0f38f3ce
noncomputable def c970tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c970trl c970trr
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c970t⟩
theorem c970tll_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tll.values = true := by
  decide +kernel
theorem c970tlr_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tlr.values = true := by
  decide +kernel
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c970tll c970tlr (by decide +kernel) c970tll_closed c970tlr_closed
theorem c970trl_closed : every (GhostNGram.checkLocal c970M c970S 2) c970trl.values = true := by
  decide +kernel
theorem c970trr_closed : every (GhostNGram.checkLocal c970M c970S 2) c970trr.values = true := by
  decide +kernel
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c970trl c970trr (by decide +kernel) c970trl_closed c970trr_closed
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 2) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 20487949217
noncomputable def c971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc40f1c3c43f133c3cf000c00f0c3c3031
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fcc0e333bcce3ff7ffdc0f43fdcff4c02
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c971t⟩
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tl.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 20487957237
noncomputable def c972t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300fc30ff00ff730020c03803cc300c4000c000c030f00033000f1
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c972t⟩
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 2) c972t.values = true := by
  decide +kernel
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 20487957437
noncomputable def c973tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc0c3f0f0fcfc3f0f03c000c3f0300c3c3f03c
noncomputable def c973tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff0c038c03ffc0fc03fd003c4f0fdfc3f73002
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3300), c973t⟩
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tl.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tr.values = true := by
  decide +kernel
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 2) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 20487957497
noncomputable def c974t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ff30020c038c03f300c400f1000c030f000ff003fd
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c974t⟩
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 2) c974t.values = true := by
  decide +kernel
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 20487957537
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fd03fc4c0fd300c40ffc33ff000f100ff03ff0303f033f0000c030f003fc0c3fc
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffff3fff0cffc30ffcc3ff33ff300fc33ce0ff3b300203ff4cffd0c03b303f
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 2) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 20487973217
noncomputable def c976tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd300c400f103fc40ff0000c030f00cfc03ff0
noncomputable def c976tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc33ce0ff3b300230ff40ffd33ff4300e
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c976t⟩
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 2) c976tl.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 2) c976tr.values = true := by
  decide +kernel
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 2) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 20487981217
noncomputable def c977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc4cf1f3c73f103c7cf0c0c70f000c00f033c30f1
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f3f38ccef33bfce303bffd300b3fdc3f43fd3ff7c0e
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c977t⟩
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  decide +kernel
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 20551989217
noncomputable def c978tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30ff4ccfd00ff4cf3d300f4c33d303f403f1300c400f100fc000300c3c00cf003fc00ff1
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f300fc033f0ff383cce0cf380f030c0380fc20ff083cc2cc00830c20cf0830ce
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c978t⟩
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 2) c978tl.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 2) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 2) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 20615989217
noncomputable def c979tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcffd00ff4c3fd303f4c33d33cf4ccfd03fc400f100fc40cf0000c030f0300c4c03d
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc0f3f03c0c33ce0ff38c03f0c3383fc20c03833c20c3083cc203f083cce
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c979t⟩
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tl.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 2) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 20679989217
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03300fc03c203f08300e003c403fd000c030f0300c73002
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 2) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 20743989217
noncomputable def c981tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff1300c400f100fc403f0000c030f0033c00ff0
noncomputable def c981tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c230ff4cffdcc008ccfd30cf4cf3d303f403fd
noncomputable def c981tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c981tll c981tlr
noncomputable def c981trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf030f33833ce0ff38300e0cf080fc20ff0830ce
noncomputable def c981trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc0cff00ffc0f3f03f0cc03f00cfc00ff
noncomputable def c981tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 963) c981trl c981trr
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c981t⟩
theorem c981tll_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tll.values = true := by
  decide +kernel
theorem c981tlr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tlr.values = true := by
  decide +kernel
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c981tll c981tlr (by decide +kernel) c981tll_closed c981tlr_closed
theorem c981trl_closed : every (GhostNGram.checkLocal c981M c981S 2) c981trl.values = true := by
  decide +kernel
theorem c981trr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981trr.values = true := by
  decide +kernel
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 963) c981trl c981trr (by decide +kernel) c981trl_closed c981trr_closed
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 2) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 20871989217
noncomputable def c982tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc008cf31003c403fd0f3c0c031000c00c300c3c0cc31
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cfc0f03300fccc3fcff08300ecfc0b33c203f083c0e
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c982t⟩
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tl.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 2) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 20935989217
noncomputable def c983tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc40c31330c4c331033c03cf0000c000f00c3c0c031
noncomputable def c983tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330200ff73002cf008c33d00fc4c03d330f4cf3d
noncomputable def c983tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c983tll c983tlr
noncomputable def c983trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03b33c203f0b3fc2cc3083cc20fc0b3f020c30b3cc2
noncomputable def c983trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f330fc033f30cfcc03f0c3383cce03c0c0c3f
noncomputable def c983tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c983trl c983trr
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c983t⟩
theorem c983tll_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tll.values = true := by
  decide +kernel
theorem c983tlr_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tlr.values = true := by
  decide +kernel
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c983tll c983tlr (by decide +kernel) c983tll_closed c983tlr_closed
theorem c983trl_closed : every (GhostNGram.checkLocal c983M c983S 2) c983trl.values = true := by
  decide +kernel
theorem c983trr_closed : every (GhostNGram.checkLocal c983M c983S 2) c983trr.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c983trl c983trr (by decide +kernel) c983trl_closed c983trr_closed
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 2) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 20999989217
noncomputable def c984tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330020300800f100ff40002300c4cc31000c030f00f3c0cf31
noncomputable def c984tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3f33cfc000303c0cc03fcff08300ecfc0b33c203f083c0e
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c984t⟩
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tl.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tr.values = true := by
  decide +kernel
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 2) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 21063989217
noncomputable def c985tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c02cfc0800f100ff73002300c4cc31000c030f00f3c0cf31
noncomputable def c985tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cfc0f03300fccc3f0f038000303f0b3fc20c0380c03
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c985t⟩
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 2) c985tl.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 2) c985tr.values = true := by
  decide +kernel
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 2) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 21191989217
noncomputable def c986t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33300fc0fc203ff730020c038c031003c433f0000c030f00ffc003fd
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c986t⟩
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 2) c986t.values = true := by
  decide +kernel
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 21319989217
noncomputable def c987tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fdcc008c03d30cf4cf3d300c400f1000c030f0033c003f1
noncomputable def c987tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc3cce03cccc03f0ff08300e0f30833c203f0830ce
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c987t⟩
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tl.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tr.values = true := by
  decide +kernel
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 2) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 21511989217
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff4c03d30cf4cf3d300c400f1000c030f0033c003f1
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0f3380f33300fc300e0c3083cc203f0830ce
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 2) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 21575989217
noncomputable def c989tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c403f1003c4c0f1033c43cf0cf3c330f0000c030f0033c0c031
noncomputable def c989tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30b30c230ff4cffdcc008c0fd333f4c33d33fc4c03d33cf403fd
noncomputable def c989tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c989tll c989tlr
noncomputable def c989trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3b3f0ecc038330eccc383fc2cff0b33c2cf30833c203f08300e
noncomputable def c989trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f33cfcc03f00cfcc33fccf3b3fcecc3383ccecf3380f33
noncomputable def c989tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c989trl c989trr
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c989t⟩
theorem c989tll_closed : every (GhostNGram.checkLocal c989M c989S 2) c989tll.values = true := by
  decide +kernel
theorem c989tlr_closed : every (GhostNGram.checkLocal c989M c989S 2) c989tlr.values = true := by
  decide +kernel
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 2) c989tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c989tll c989tlr (by decide +kernel) c989tll_closed c989tlr_closed
theorem c989trl_closed : every (GhostNGram.checkLocal c989M c989S 2) c989trl.values = true := by
  decide +kernel
theorem c989trr_closed : every (GhostNGram.checkLocal c989M c989S 2) c989trr.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 2) c989tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c989trl c989trr (by decide +kernel) c989trl_closed c989trr_closed
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 2) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 21639989217
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccc03f03f08300e00ccc03fdcc008c031000c030f0003c40cc2
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 2) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 21703989217
noncomputable def c991t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3300fc0cf30c0380f3300fcc03fdcc008c031000c030f0003c40fc2
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c991t⟩
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 2) c991t.values = true := by
  decide +kernel
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 20615997217
noncomputable def c992t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03fcc008300e03f0c00f1000c030f0300c403fd
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c992t⟩
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 2) c992t.values = true := by
  decide +kernel
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 20679997217
noncomputable def c993tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x31890000a9901580000a040000003281000068dde571bc00d1bc80000000060000280d1bb046300346f237bc00d1bc8
noncomputable def c993tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xac28000302463668df7871bd9a37de1def668df78408900d15ddc6d8001bb177b60006ec54624001bb1408c1a37de1
noncomputable def c993tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3816346880665) c993tll c993tlr
noncomputable def c993trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x37bc0006976def6034597918c0006976c6f0001a5d918d80d165e000a000183808c00d192e001068de4fb1bd80d165e
noncomputable def c993trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xde24001a35c08c00ddc4bc624001a35f7bd80ddc330158001a25d18d80ddc33c6f603770cc0041a2bc4b
noncomputable def c993tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74380291) c993trl c993trr
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3378662867714) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x346e03440030000), (unpackWindows 13 3 5 0x6f7bc6f68c6f7bc6378463004637896312015800200028000), c993t⟩
theorem c993tll_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tll.values = true := by
  decide +kernel
theorem c993tlr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tlr.values = true := by
  decide +kernel
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3816346880665) c993tll c993tlr (by decide +kernel) c993tll_closed c993tlr_closed
theorem c993trl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993trl.values = true := by
  decide +kernel
theorem c993trr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993trr.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74380291) c993trl c993trr (by decide +kernel) c993trl_closed c993trr_closed
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 2) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3378662867714) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 20743997217
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffd33ff403fd03fc4c0fd30ff43ff0300c433f0000c030f003fc000f1
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffccfff303fc03ff30ffc0fc30ff0c3fce0c03833ce0cf0cc03f
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 2) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 2) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 2) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 20935997217
noncomputable def c995tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff7300230cf4c03d00cf4cf3d003c4033103cc40cf0000c030f0300c403f1
noncomputable def c995tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cfc0fc30330c3cc3300fc30ce0f3383fc20f30833c20c03830c3
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c995t⟩
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 2) c995tl.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 2) c995tr.values = true := by
  decide +kernel
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 2) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 20999997217
noncomputable def c996tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33002cf00800f100ff40002300c4cc31000c030f00f3c0cf31
noncomputable def c996tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3f33cfc0c0303f0cc03f0c0383c0ecfc0b33c2cff080003
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c996t⟩
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tl.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tr.values = true := by
  decide +kernel
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 2) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 21063997217
noncomputable def c997tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c02cfc0800f100ff73002300c4cc31000c030f00f3c0cf31
noncomputable def c997tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cfc0fc3300fccc3f0000c0c03cff08300e0f0380f03
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c997t⟩
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tl.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tr.values = true := by
  decide +kernel
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 2) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 21575997217
noncomputable def c998tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffd303f403fd30ff400f1000c030f0300c40ff1
noncomputable def c998tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc0ff30ffcc3fcecc008300e0cf3833f3
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c998t⟩
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tl.values = true := by
  decide +kernel
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tr.values = true := by
  decide +kernel
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 2) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 21639997217
noncomputable def c999t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3300fc033303f08300e03ccc03fdcc008c031000c030f0003c40cc2
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c999t⟩
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 2) c999t.values = true := by
  decide +kernel
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 21703997217
noncomputable def c1000t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03fcc008300e03fcc00f1000c030f0300c403fd
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1000t⟩
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000t.values = true := by
  decide +kernel
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 21767845217
noncomputable def c1001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fcc02303bc0ec3c4cf100c303103c7cf1
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1001t⟩
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  decide +kernel
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 23111853217
noncomputable def c1002tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1ccc40f1c3c70f000c033003c3031
noncomputable def c1002tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2cc34c023c0b00d3fc7ff1003430d
noncomputable def c1002tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1002tll c1002tlr
noncomputable def c1002trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303c338ccef338f0e330bcc230380ce
noncomputable def c1002trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cff03f3c0ff0300fc33f
noncomputable def c1002tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c1002trl c1002trr
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1002t⟩
theorem c1002tll_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tll.values = true := by
  decide +kernel
theorem c1002tlr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tlr.values = true := by
  decide +kernel
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1002tll c1002tlr (by decide +kernel) c1002tll_closed c1002tlr_closed
theorem c1002trl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002trl.values = true := by
  decide +kernel
theorem c1002trr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002trr.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c1002trl c1002trr (by decide +kernel) c1002trl_closed c1002trr_closed
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 23111893217
noncomputable def c1003tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0300c43330cccc000f00f0c33c30000c03030cc0c00330
noncomputable def c1003tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcd30334c00d33034c30d033c4ccf130cc400f1303c403f1
noncomputable def c1003tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c1003tll c1003tlr
noncomputable def c1003trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300ecc0380cc20f30b3cc2ccc0830c2333373002cf00b30c2
noncomputable def c1003trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cfcc03f330fc033f0c3383ccecf038330eccc380303
noncomputable def c1003tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c1003trl c1003trr
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1003t⟩
theorem c1003tll_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tll.values = true := by
  decide +kernel
theorem c1003tlr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tlr.values = true := by
  decide +kernel
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c1003tll c1003tlr (by decide +kernel) c1003tll_closed c1003tlr_closed
theorem c1003trl_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003trl.values = true := by
  decide +kernel
theorem c1003trr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003trr.values = true := by
  decide +kernel
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c1003trl c1003trr (by decide +kernel) c1003trl_closed c1003trr_closed
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 23111973217
noncomputable def c1004tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0fd300f4c33d00fc4c031003c40ff103fc03cf00cfc030f0000c000f0033c03ff0
noncomputable def c1004tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f00c0cc03f0cf3830ce0f3383fce0330b30020c3080ffd00ff4c3fd33ff4300e
noncomputable def c1004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c1004tl c1004tr
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1004t⟩
theorem c1004tl_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tl.values = true := by
  decide +kernel
theorem c1004tr_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tr.values = true := by
  decide +kernel
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c1004tl c1004tr (by decide +kernel) c1004tl_closed c1004tr_closed
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 23175845217
noncomputable def c1005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c23008f0203080f100c3031ccc70f1
noncomputable def c1005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cff3033038f0e0c0cf03
noncomputable def c1005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1005tl c1005tr
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1005t⟩
theorem c1005tl_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tl.values = true := by
  decide +kernel
theorem c1005tr_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tr.values = true := by
  decide +kernel
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1005tl c1005tr (by decide +kernel) c1005tl_closed c1005tr_closed
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 23239845217
noncomputable def c1006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c23008f0203080f100c3031ccc70f1
noncomputable def c1006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cff3033038f0e0c0cf03
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1006t⟩
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tl.values = true := by
  decide +kernel
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tr.values = true := by
  decide +kernel
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 23303845217
noncomputable def c1007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3308f02030b0c203c70f100c3031ccc4c02
noncomputable def c1007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc03fc0fc33f3c0c0c33c38303cc0f0c3
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1007t⟩
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tl.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tr.values = true := by
  decide +kernel
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 23431845217
noncomputable def c1008tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc30b3002cf00b3302330c4c331000c00c30300c400f1
noncomputable def c1008tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cfcc03f330fc033f0c0383c0e033083cc2cf3080303
noncomputable def c1008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c1008tl c1008tr
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1008t⟩
theorem c1008tl_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008tl.values = true := by
  decide +kernel
theorem c1008tr_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008tr.values = true := by
  decide +kernel
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c1008tl c1008tr (by decide +kernel) c1008tl_closed c1008tr_closed
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 23495845217
noncomputable def c1009tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30830c2cf0083302ccc08c331003c40c31000c0c031330c73002
noncomputable def c1009tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30cfcc03f030fccc3f0c0383c0e033083cc2cf3080303
noncomputable def c1009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c1009tl c1009tr
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1009t⟩
theorem c1009tl_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tl.values = true := by
  decide +kernel
theorem c1009tr_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tr.values = true := by
  decide +kernel
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c1009tl c1009tr (by decide +kernel) c1009tl_closed c1009tr_closed
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 23559845217
noncomputable def c1010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc308cc23c0b00230080c2c3c733103c703100c00310cc4002
noncomputable def c1010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfc03fcc0cf03c0ff003300cf0ec038c0e000c303
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1010t⟩
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tl.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tr.values = true := by
  decide +kernel
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 23623845217
noncomputable def c1011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc23038f02030b0c203c70f100c3031ccc4c02
noncomputable def c1011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc03fc0fc33f0c0f303000f003300cf03
noncomputable def c1011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1011tl c1011tr
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1011t⟩
theorem c1011tl_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tl.values = true := by
  decide +kernel
theorem c1011tr_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tr.values = true := by
  decide +kernel
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1011tl c1011tr (by decide +kernel) c1011tl_closed c1011tr_closed
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 23751877217
noncomputable def c1012tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330020c30800f100f340fcd0cfc03ff0000c030f00f3c0c031
noncomputable def c1012tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff03ffc033f003fc0cff00ccc0f3300f080fc20c038c03f
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1012t⟩
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tl.values = true := by
  decide +kernel
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tr.values = true := by
  decide +kernel
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 23751893217
noncomputable def c1013tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031330c430f0cccc00f300f3c33c3000cc33030000c030300f0c03330
noncomputable def c1013tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd03334cf0d33034c30d00334ccf130fc4c0f133cc400f1033c4c00d
noncomputable def c1013tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c1013tll c1013tlr
noncomputable def c1013trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300ecc03b3cc2033083cc2ccf0b3f020c30b3c0200f373002ccc0b30c2
noncomputable def c1013trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33f33cfccc3f00cccc03f00cff3f0ecc33b330ecf038330e0fc3b3cce
noncomputable def c1013tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c1013trl c1013trr
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1013t⟩
theorem c1013tll_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tll.values = true := by
  decide +kernel
theorem c1013tlr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tlr.values = true := by
  decide +kernel
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c1013tll c1013tlr (by decide +kernel) c1013tll_closed c1013tlr_closed
theorem c1013trl_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013trl.values = true := by
  decide +kernel
theorem c1013trr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013trr.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c1013trl c1013trr (by decide +kernel) c1013trl_closed c1013trr_closed
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 23751973217
noncomputable def c1014tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333f403fd003c40ff1303f40ff00ffc03cf0000c030f00cfc0c031
noncomputable def c1014tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03f00cfc33ce0ff3803330c3080cc203ff4cffdcc008300e
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1014t⟩
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tl.values = true := by
  decide +kernel
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tr.values = true := by
  decide +kernel
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 23815853217
noncomputable def c1015tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c703100c033003c3331
noncomputable def c1015tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c23008f02030830dcfc400dc03730d
noncomputable def c1015tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1015tll c1015tlr
noncomputable def c1015trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce033b0ce3338f0ef308c0ef03bf0e
noncomputable def c1015trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfc03fccccf33fccf03f
noncomputable def c1015tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1015trl c1015trr
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1015t⟩
theorem c1015tll_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tll.values = true := by
  decide +kernel
theorem c1015tlr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tlr.values = true := by
  decide +kernel
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1015tll c1015tlr (by decide +kernel) c1015tll_closed c1015tlr_closed
theorem c1015trl_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015trl.values = true := by
  decide +kernel
theorem c1015trr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015trr.values = true := by
  decide +kernel
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1015trl c1015trr (by decide +kernel) c1015trl_closed c1015trr_closed
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 23815893217
noncomputable def c1016tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x391e00cd8d9e478db3632531e00cd8d9e478033632400c49b6d35003166db4d791e364d8c90012db362640005b55281e478000226405500002810000000060000036daae00000000ca0400c19b6d35
noncomputable def c1016tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x23c899b2e36000ad936caa3c88006e360000db3709800036cd302000a000143800280cdb2a2a8a0000c0805549b67e9015566d9fa791e36cd8d9e478d93636531e36cd8d9015466d9fa63c88000302
noncomputable def c1016tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1313780062425) c1016tll c1016tlr
noncomputable def c1016trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x23c8b6cdb728f220336dc8098b6cdb722a9edb36568aa780cd95a2a9ed93656809880cdb728f2366db8da3c8c9b6e36026366db8da3c899b6e368f2366cb8d809899b6e36026326db8d8002b6da556
noncomputable def c1016trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4c7966d9b1f91e59b66c7e47866d9b1c00499b66c74c7866d9b1c004d9b66c74c780019b1c05549b26bf015566c9afc00049b669701540019a5c00019b6697015466c9aff91e00066c7
noncomputable def c1016tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94004355) c1016trl c1016trr
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2459080273462) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x6db566da4db19b6b36526c8cd936cd6c9a03340030000), (unpackWindows 8 3 5 0xe47898f23c88131015400240028000), c1016t⟩
theorem c1016tll_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tll.values = true := by
  decide +kernel
theorem c1016tlr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tlr.values = true := by
  decide +kernel
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1313780062425) c1016tll c1016tlr (by decide +kernel) c1016tll_closed c1016tlr_closed
theorem c1016trl_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016trl.values = true := by
  decide +kernel
theorem c1016trr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016trr.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94004355) c1016trl c1016trr (by decide +kernel) c1016trl_closed c1016trr_closed
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2459080273462) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 23815973217
noncomputable def c1017tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x168d5a5793e00009990001568ca040005b75281000158d5a540003edbae001540000a04002c6b1aa80000000060000046ad180000afb46aa00000003281
noncomputable def c1017tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a8a0000c0a7c98000302e4f8fb3e76405519f68ed015567da3b533e00cf9d9e4f8033e76400c19f6dbd015558d62d40555a358b5003167db6f533e3ecf9d9
noncomputable def c1017tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1273821593) c1017tll c1017tlr
noncomputable def c1017trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x266033edca7c980cfb72026767db8fa7c9d9f6e3e000afb6d55a7c98006e3e026667db8f80003ecfc26000a0001438002c6ad50e000a033ecaa7c999f6e3e
noncomputable def c1017trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4cf967d9f3f93e59f67cf4cf867d9f3f93e19f67cf001367d9f3d33e00067cfe4f80019f3c05500067979f26fb3edc800059e6483000067d9e5c00499f67cf
noncomputable def c1017tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41270705010) c1017trl c1017trr
noncomputable def c1017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65860354) c1017tl c1017tr
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x7db767d8cfb5a35ac6afb46358becf019f1ab40030000), (unpackWindows 8 3 5 0xe4f899f27c98133015400240028000), c1017t⟩
theorem c1017tll_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017tll.values = true := by
  decide +kernel
theorem c1017tlr_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017tlr.values = true := by
  decide +kernel
theorem c1017tl_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1273821593) c1017tll c1017tlr (by decide +kernel) c1017tll_closed c1017tlr_closed
theorem c1017trl_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017trl.values = true := by
  decide +kernel
theorem c1017trr_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017trr.values = true := by
  decide +kernel
theorem c1017tr_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41270705010) c1017trl c1017trr (by decide +kernel) c1017trl_closed c1017trr_closed
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65860354) c1017tl c1017tr (by decide +kernel) c1017tl_closed c1017tr_closed
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 23879845217
noncomputable def c1018t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03f00cfc3cc20c0380333cc00830c2000c0c031003c40cc2
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1018t⟩
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018t.values = true := by
  decide +kernel
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 23943853217
noncomputable def c1019tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc703100c033003c3331
noncomputable def c1019tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc2030b0c23308c02c03430dcc34f02
noncomputable def c1019tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1019tll c1019tlr
noncomputable def c1019trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333ccccce3c380cec33bcce
noncomputable def c1019trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffc3ff3cc03fc0fc33f
noncomputable def c1019tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1019trl c1019trr
noncomputable def c1019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1019tl c1019tr
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1019t⟩
theorem c1019tll_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tll.values = true := by
  decide +kernel
theorem c1019tlr_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tlr.values = true := by
  decide +kernel
theorem c1019tl_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1019tll c1019tlr (by decide +kernel) c1019tll_closed c1019tlr_closed
theorem c1019trl_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019trl.values = true := by
  decide +kernel
theorem c1019trr_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019trr.values = true := by
  decide +kernel
theorem c1019tr_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1019trl c1019trr (by decide +kernel) c1019trl_closed c1019trr_closed
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1019tl c1019tr (by decide +kernel) c1019tl_closed c1019tr_closed
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 23943893217
noncomputable def c1020tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cc400f1cccc0c031330c73c3000cc33030000c030300f0c03330
noncomputable def c1020tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf00b330203334cccdcc008c30d00334c00d033c4ccf133034c0cd
noncomputable def c1020tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c1020tll c1020tlr
noncomputable def c1020trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33b30cecf038330eccc38300ecc0383cc2cc3080cc2cf3083c0e
noncomputable def c1020trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33f3ccfccc3f3f0fc033f0f3ccc03fcf33803330c3ccf03f
noncomputable def c1020tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c1020trl c1020trr
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1020t⟩
theorem c1020tll_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tll.values = true := by
  decide +kernel
theorem c1020tlr_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tlr.values = true := by
  decide +kernel
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c1020tll c1020tlr (by decide +kernel) c1020tll_closed c1020tlr_closed
theorem c1020trl_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020trl.values = true := by
  decide +kernel
theorem c1020trr_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020trr.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c1020trl c1020trr (by decide +kernel) c1020trl_closed c1020trr_closed
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 23943973217
noncomputable def c1021tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff403fd30ff4c0fd300f4c33d333f400f10ffc0c0310cfc000300c3c03cf003fc00ff1
noncomputable def c1021tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf33f3c0fc033f0f3cc03330c3ccc03f0cf3830ce0f3380cc2cc00830c20c0383fce
noncomputable def c1021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1021tl c1021tr
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1021t⟩
theorem c1021tl_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021tl.values = true := by
  decide +kernel
theorem c1021tr_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021tr.values = true := by
  decide +kernel
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1021tl c1021tr (by decide +kernel) c1021tl_closed c1021tr_closed
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1022M : Machine 4 := unpackMachine4 24071853217
noncomputable def c1022tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc00830c23003403f130fc4c30d003c70cf0300c700f0000c30030033c0c0f1
noncomputable def c1022tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f30cfc03330f33b3cce300ff300e0c33b3cc2033083cc20c03b30ce
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1022t⟩
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tl.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tr.values = true := by
  decide +kernel
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 24071869217
noncomputable def c1023tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0080002c0008c30d30034030d00f3403f1300c400f1033c00030003c030f00f3c0000d
noncomputable def c1023tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f30cccc03f300cc3cce000cc03330c338300e003380cc2c030830c2c33080cce
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1023t⟩
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 2) c1023tl.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 2) c1023tr.values = true := by
  decide +kernel
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 2) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 24071893217
noncomputable def c1024tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031330c43330cccc00cf00f0c33c30000c03030cc0c00330
noncomputable def c1024tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30334cc0d30c3400cd333c403f1003c4c0f1033c4c00d
noncomputable def c1024tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c1024tll c1024tlr
noncomputable def c1024trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300ecc0380cc20f30b3cc2ccc0830c2333373002cf00b30c2
noncomputable def c1024trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cfcc03f330fc033f0c3383ccecf038330eccc380333
noncomputable def c1024tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c1024trl c1024trr
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1024t⟩
theorem c1024tll_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024tll.values = true := by
  decide +kernel
theorem c1024tlr_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024tlr.values = true := by
  decide +kernel
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c1024tll c1024tlr (by decide +kernel) c1024tll_closed c1024tlr_closed
theorem c1024trl_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024trl.values = true := by
  decide +kernel
theorem c1024trr_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024trr.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c1024trl c1024trr (by decide +kernel) c1024trl_closed c1024trr_closed
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 24071901217
noncomputable def c1025tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc43c3130cc400f1300c43031000c00cf0000c4cc31
noncomputable def c1025tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f008f0020f00b3c0230c343002300340c0d330373002
noncomputable def c1025tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c1025tll c1025tlr
noncomputable def c1025trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33b3cc20c0383c0ecc3080cc23cc0800c20c3083cc2
noncomputable def c1025trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f330fc3c3f00cfcc03f0f3380333000fc303f
noncomputable def c1025tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1025trl c1025trr
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1025t⟩
theorem c1025tll_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025tll.values = true := by
  decide +kernel
theorem c1025tlr_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025tlr.values = true := by
  decide +kernel
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c1025tll c1025tlr (by decide +kernel) c1025tll_closed c1025tlr_closed
theorem c1025trl_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025trl.values = true := by
  decide +kernel
theorem c1025trr_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025trr.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1025trl c1025trr (by decide +kernel) c1025trl_closed c1025trr_closed
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 24071909217
noncomputable def c1026tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333020f00b3c020c008cc0d30c37300200fc4c331003c4c031000c00cf0330c4c00d
noncomputable def c1026tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33f330fc033f000fc3cce00cccc03f0f03b3cc20c0380cc20c30b30c20f30830ce
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1026t⟩
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tl.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tr.values = true := by
  decide +kernel
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 24071941217
noncomputable def c1027tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x53ae03363254e749b2bb5739d26caed5ce719b2bb52a9c66caed54e719b2bb52a9d26caed4aaab64d899bc70000226711c00008990000000ca0400000001800000d32460005500002810000648ca0405549a6aa5
noncomputable def c1027tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8e22001b0d800280cd92a75e2001b0d8002800050e8e220000c08000364d302000ad32543b11c364d8c9ac70d936326f1c364d8c953aed936326b1c00cd8c9bc70033632711c00cd8c973aed936324aa28000302
noncomputable def c1027tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1987362740425) c1027tll c1027tlr
noncomputable def c1027trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1269920dd78b64d9628e22d93658a38880cd96255620336589d7880cd9625562d9365894e7364d75e0154d935d58aa7364d75e75e326cb0d9d7899b2c368e2266cb0d9558c9b2c368e2326cb0d9ce7364d75e
noncomputable def c1027trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xc47126c9b1eb1c49b26c7bc7126c9b1d4ebc9b26c7c47066c9b1caaac9b26c773af26c9b1eb1c19b26c753ae66c9b1dceb99b26c7c4700019b1c00019b2697ac700019b1ef1c00066c72aaa66c9b1ef1c19b26c7
noncomputable def c1027tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817040023) c1027trl c1027trr
noncomputable def c1027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1466892495926) c1027tl c1027tr
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x936466c9b2680cd699326980030000), (unpackWindows 15 3 5 0x188e2f1c563873aea75caaac71175e2aac5ce729ce2a9c02a80028000), c1027t⟩
theorem c1027tll_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027tll.values = true := by
  decide +kernel
theorem c1027tlr_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027tlr.values = true := by
  decide +kernel
theorem c1027tl_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1987362740425) c1027tll c1027tlr (by decide +kernel) c1027tll_closed c1027tlr_closed
theorem c1027trl_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027trl.values = true := by
  decide +kernel
theorem c1027trr_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027trr.values = true := by
  decide +kernel
theorem c1027tr_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817040023) c1027trl c1027trr (by decide +kernel) c1027trl_closed c1027trr_closed
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1466892495926) c1027tl c1027tr (by decide +kernel) c1027tl_closed c1027tr_closed
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 24071949217
noncomputable def c1028tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc308c33dcc00830c2003c403f1000c00cf0300c4c03d
noncomputable def c1028tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f00cccc03f00cfc30ce0f30b3cc20c0383cce
noncomputable def c1028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c1028tl c1028tr
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1028t⟩
theorem c1028tl_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tl.values = true := by
  decide +kernel
theorem c1028tr_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tr.values = true := by
  decide +kernel
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c1028tl c1028tr (by decide +kernel) c1028tl_closed c1028tr_closed
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 24071973217
noncomputable def c1029tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccfd30cf4c0fd03fc400f100fc4c03d0ffc033f003fc00cf0000c030f00f3c0c031
noncomputable def c1029tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300fc033f0ff383cce0cf3803330c03830c203308cffd30ff40ffdcc00830ce
noncomputable def c1029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1029tl c1029tr
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1029t⟩
theorem c1029tl_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029tl.values = true := by
  decide +kernel
theorem c1029tr_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029tr.values = true := by
  decide +kernel
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1029tl c1029tr (by decide +kernel) c1029tl_closed c1029tr_closed
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 24071981217
noncomputable def c1030tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1333c7c0f10c3c730f1f00c400f1000c00cf0300c4c0f1
noncomputable def c1030tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c23c308c33dcc00830c2300f4033d0f3c73cf100fc7033d
noncomputable def c1030tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c1030tll c1030tlr
noncomputable def c1030trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ce03338330eccc38f30e0c03b300e0f30b3cc23f308f00e
noncomputable def c1030trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccfcc33ff0cfc333f300ffc03ff33383cce00ccc033f
noncomputable def c1030tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c1030trl c1030trr
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30fc300), c1030t⟩
theorem c1030tll_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tll.values = true := by
  decide +kernel
theorem c1030tlr_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tlr.values = true := by
  decide +kernel
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c1030tll c1030tlr (by decide +kernel) c1030tll_closed c1030tlr_closed
theorem c1030trl_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030trl.values = true := by
  decide +kernel
theorem c1030trr_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030trr.values = true := by
  decide +kernel
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c1030trl c1030trr (by decide +kernel) c1030trl_closed c1030trr_closed
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 24071989217
noncomputable def c1031tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc008c03d30cf400f1000c00cf0300c403f1
noncomputable def c1031tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc0333300fc30ce033083cc20c0383cce
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1031t⟩
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031tl.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031tr.values = true := by
  decide +kernel
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 24135845217
noncomputable def c1032tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330b30020c30b30c2303c40cf1000c0c031003c4ccf1
noncomputable def c1032tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f00cccc03f00cfc330ecf308300ecc03b330e
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1032t⟩
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032tl.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032tr.values = true := by
  decide +kernel
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 24199845217
noncomputable def c1033t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc300e00cccc03fcc00830c2000c0c031003c40cc2
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1033t⟩
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033t.values = true := by
  decide +kernel
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 24263845217
noncomputable def c1034t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03f00cfc03f300ccc0cf303fcc30c20330800f1000c0c031cc008300e
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1034t⟩
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034t.values = true := by
  decide +kernel
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 24391845237
noncomputable def c1035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ff0c330380c3330c0f1c3c700c00c000cc0c4c02
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1035t⟩
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  decide +kernel
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 24391845257
noncomputable def c1036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fc30cc0e030ccc3c3c703103c700c00c000c00c4c02
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1036t⟩
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  decide +kernel
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 24391845277
noncomputable def c1037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccc300fc0c3000f003c30cc02c3c4002c0c4030003300c03c4c0e
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1037t⟩
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  decide +kernel
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 24391845297
noncomputable def c1038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fc30c003030ccc330080f1c3c700c00c000cc0c4c0e
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1038t⟩
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  decide +kernel
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 24391845377
noncomputable def c1039t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc03f0030c300e0000c30c30c00800f100008c00c000c0000c300c73002
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1039t⟩
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039t.values = true := by
  decide +kernel
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 24391845397
noncomputable def c1040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02303b0f133c7cf1c03303100c303000300f1
noncomputable def c1040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccc3f30c03ff00c0c3000f003300f0c3
noncomputable def c1040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1040tl c1040tr
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1040t⟩
theorem c1040tl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tl.values = true := by
  decide +kernel
theorem c1040tr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tr.values = true := by
  decide +kernel
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1040tl c1040tr (by decide +kernel) c1040tl_closed c1040tr_closed
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 24391845477
noncomputable def c1041t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ff0c330380c3330c0f1c3c703c00c003cc0c4c02
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1041t⟩
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  decide +kernel
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 24391845497
noncomputable def c1042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c703c00c303000f3031
noncomputable def c1042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f330fcc300fc0c3303bc0e300f0c3
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1042t⟩
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tl.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tr.values = true := by
  decide +kernel
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 24391845557
noncomputable def c1043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c703100c003cc0f00f1
noncomputable def c1043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcc300ff0c3303bc0e030ccc3
noncomputable def c1043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1043tl c1043tr
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1043t⟩
theorem c1043tl_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tl.values = true := by
  decide +kernel
theorem c1043tr_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tr.values = true := by
  decide +kernel
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1043tl c1043tr (by decide +kernel) c1043tl_closed c1043tr_closed
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 24455853217
noncomputable def c1044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ff0c330380c3330c00dc0340f100c3031c3c4c02
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1044t⟩
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  decide +kernel
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 24455893217
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c4c00d003c4c0f1033c43330cccc33030000c0303000cc0c031
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c3300fc330eccc3830c3cc008300e303340ccd33337300e
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 24455973217
noncomputable def c1046tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f400f103fc4c03d03fc03ff0000c030f00cfc0c031
noncomputable def c1046tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f0cf383fce0c30f300230ff40ffd33ff4300e
noncomputable def c1046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1046tl c1046tr
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1046t⟩
theorem c1046tl_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tl.values = true := by
  decide +kernel
theorem c1046tr_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tr.values = true := by
  decide +kernel
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1046tl c1046tr (by decide +kernel) c1046tl_closed c1046tr_closed
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 24519845217
noncomputable def c1047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fc30cc0e030ccc3003b0f1300b03100c003103c700e
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1047t⟩
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  decide +kernel
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 24711845257
noncomputable def c1048t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc300e0c30c00f1000c0030c300c73002
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1048t⟩
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048t.values = true := by
  decide +kernel
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 24711845277
noncomputable def c1049tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333020030800f1cc00b3c02300c4cc31000c00c3000c30c331
noncomputable def c1049tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cfc3cc3300fccc3f0f03803030330b3cc20c03830c3
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1049t⟩
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049tl.values = true := by
  decide +kernel
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049tr.values = true := by
  decide +kernel
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 24711845297
noncomputable def c1050tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x273419f465c9cd067e16c005419f465c2cd067d197005419f85b00000000060000019f4614000067e16c0b3419f85b0
noncomputable def c1050tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x150033ef84b39bf0b9a19ce6fc2e684002bf0b9a10000000ca040003f0b28145f40002264059bf0b9a1
noncomputable def c1050tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548578945) c1050tll c1050tlr
noncomputable def c1050trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa8b8006d3e016667e10b8b3999f842e9ce667e10b8002800040e9cd0033ef84a828000302bea20000c0800299f842e
noncomputable def c1050trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9a2e033e9ae68600cfc532a2e033e9ac00600cfc5301500019e5c00280cfa2345f40019f1ca8600cfc53
noncomputable def c1050tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2648786890046) c1050trl c1050trr
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 769873738721) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x33f0033c0030000), (unpackWindows 11 3 5 0x8bea68b95179ce659cc059ce682cd002a00028000), c1050t⟩
theorem c1050tll_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050tll.values = true := by
  decide +kernel
theorem c1050tlr_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050tlr.values = true := by
  decide +kernel
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548578945) c1050tll c1050tlr (by decide +kernel) c1050tll_closed c1050tlr_closed
theorem c1050trl_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050trl.values = true := by
  decide +kernel
theorem c1050trr_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050trr.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2648786890046) c1050trl c1050trr (by decide +kernel) c1050trl_closed c1050trr_closed
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 769873738721) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 24711845337
noncomputable def c1051tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c0230cc400f1cc008c031000c00c3000c30cc31
noncomputable def c1051tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f0f30cc03f330fc3c0ecc30b3cc20c03830c3
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1051t⟩
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tl.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tr.values = true := by
  decide +kernel
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 24711845377
noncomputable def c1052tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc0b30020300b3c02330c4c331000c0030c300c400f1
noncomputable def c1052tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f0f30cc03f330fc0003cf308300e0f03830c3
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1052t⟩
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tl.values = true := by
  decide +kernel
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tr.values = true := by
  decide +kernel
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 24711845397
noncomputable def c1053tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33302003c73002cf008cc31000c0030c300c4c331
noncomputable def c1053tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f0f30cc03f330fc0c03cf308300e0f03830c3
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1053t⟩
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053tl.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053tr.values = true := by
  decide +kernel
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 24711845457
noncomputable def c1054tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c7c031003c430f13ccf3f33c000c0033c0ccf0c031
noncomputable def c1054tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03f3c30ff0c3300fff00ecc008300e3c03830c3
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1054t⟩
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054tl.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054tr.values = true := by
  decide +kernel
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 24711845477
noncomputable def c1055tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330c20f30b3002033c4ccf10c308c031003c4033c000c0033030cf0c0f1
noncomputable def c1055tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc33f0f30f3cc3300fc30c3cc30c330e0c03b300eccc380cc3
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1055t⟩
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tl.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tr.values = true := by
  decide +kernel
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 24711845497
noncomputable def c1056t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc300e0c30c00f1000c0033c300c73002
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1056t⟩
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056t.values = true := by
  decide +kernel
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 24711845557
noncomputable def c1057tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb3500cfbd19ce6fa366a405500cfbd10166fa366a557c0000899000afa366a4b39be8d9a90000000ca0673519f46dc01500000a0405519f46dc0000000060000019f46942cd467d1b700003e8d281
noncomputable def c1057tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2aae033e98e6ab80cfa63000a033e88e6ab8006c3e01500019e5d57c00067c79ce667d14d805999f45362ce667d14d8002800040e2a0a0000c0af888000302000a67d14d8aab8006c3e
noncomputable def c1057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2694287522769) c1057tl c1057tr
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x33e8033c0030000), (unpackWindows 12 3 5 0x55f1355caabce732ce602ce735166a015402a00028000), c1057t⟩
theorem c1057tl_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tl.values = true := by
  decide +kernel
theorem c1057tr_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tr.values = true := by
  decide +kernel
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2694287522769) c1057tl c1057tr (by decide +kernel) c1057tl_closed c1057tr_closed
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 24711845577
noncomputable def c1058tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc0800f1cc00b3c02300c4cc31000c00c3000cf0c331
noncomputable def c1058tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cfc3cc3300fccc3f0f03803030330b3cc20c03830c3
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1058t⟩
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tl.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tr.values = true := by
  decide +kernel
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 24711845597
noncomputable def c1059tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc008c0f1033c4ccf130cf0c031000c0033000cf000f1
noncomputable def c1059tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f0330c3cc3cf30c30c3cc038330eccc3b30c3
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1059t⟩
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tl.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tr.values = true := by
  decide +kernel
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 24775853217
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30034c0f100fc4c3f1c03c0c031000c30030003c000f1
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03fcc33830c3cc30f300e30c3730020c03830ce
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 24775893217
noncomputable def c1061tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c02003c4030dcc008cc31000c00c30300c4c331
noncomputable def c1061tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f0f30cc03f330fc3c0ecc30b3cc20c03830c3
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1061t⟩
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tl.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tr.values = true := by
  decide +kernel
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 24775973217
noncomputable def c1062tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf4c33d03fc400f100fc4c03d0ffc033f003fc00cf0000c030f00f3c0c031
noncomputable def c1062tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c3300fc33ce0c3383cce0ff38cffdcc008c3fd333f403fd03ff4300e
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1062t⟩
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062tl.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062tr.values = true := by
  decide +kernel
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 24839845217
noncomputable def c1063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xe3c08cc20c0b002300b302c3c733103c703100c00310cc4002
noncomputable def c1063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff33f00ff0c3330f03f300c003c00f30e303830e3c380c3
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1063t⟩
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tl.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tr.values = true := by
  decide +kernel
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 25031845237
noncomputable def c1064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7c0c00c30303033031
noncomputable def c1064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcf300ff0f3303bc0e03cccf3
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1064t⟩
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tl.values = true := by
  decide +kernel
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tr.values = true := by
  decide +kernel
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 25031845257
noncomputable def c1065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f33cc0f3c3cfcf330080f1c3c7c0c00c0c0cc0c4c0e
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1065t⟩
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  decide +kernel
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 25031845337
noncomputable def c1066t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300ff30020c03830f33c030c031000c0000c0c03000f1
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1066t⟩
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066t.values = true := by
  decide +kernel
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 25031845377
noncomputable def c1067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccf300fc0f3c038c0ec3ccc0203c70f100c40303033c0cc0c400e
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1067t⟩
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  decide +kernel
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 25095853217
noncomputable def c1068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d33c7cf130340f100c3030c0c70f1
noncomputable def c1068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcf300ff0f3303bc0e03cccf3
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1068t⟩
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tl.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tr.values = true := by
  decide +kernel
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 25159845217
noncomputable def c1069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fccf303cf0f3f3ccc0230380f100c3031c3c7c0e
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1069t⟩
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  decide +kernel
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 25351845237
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300ff30020c03830f300f30c031000c0000c0033000f1
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 25415893217
noncomputable def c1071tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031330c43f30cccc00f30cfcc33c3000cc33030000c030300f0c03330
noncomputable def c1071tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd03334cf0d33034c30d00334ccf130fc4c0f133cc400f1033c4c00d
noncomputable def c1071tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c1071tll c1071tlr
noncomputable def c1071trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0ecf038300ecf30b33c2cc03b3302cfc0b300200f34c3cdcf00b30c2
noncomputable def c1071trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33f33cfcc03f0f3cf3cf3330ff3cce0c3cf3f0eccc383f0ecc33b30f3
noncomputable def c1071tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1071trl c1071trr
noncomputable def c1071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1071tl c1071tr
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1071t⟩
theorem c1071tll_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tll.values = true := by
  decide +kernel
theorem c1071tlr_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tlr.values = true := by
  decide +kernel
theorem c1071tl_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c1071tll c1071tlr (by decide +kernel) c1071tll_closed c1071tlr_closed
theorem c1071trl_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071trl.values = true := by
  decide +kernel
theorem c1071trr_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071trr.values = true := by
  decide +kernel
theorem c1071tr_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1071trl c1071trr (by decide +kernel) c1071trl_closed c1071trr_closed
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1071tl c1071tr (by decide +kernel) c1071tl_closed c1071tr_closed
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 25415973217
noncomputable def c1072tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fd003c40ff1303f43ff0000c033f003fc0c031
noncomputable def c1072tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc3fce0c3cc300e03ff4cffdcc00833ce
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1072t⟩
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tl.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tr.values = true := by
  decide +kernel
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 25479893217
noncomputable def c1073tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10fd000089901500000a0400000032810000dc4ca04b5419b89a80000000060000019b89a8015066e26a2b5419b89a8
noncomputable def c1073tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d500335f86a8500cdc5d01500335f8400500cdc5d016adc4ea84b5ab713aa1ad6adc4ea84a8500cdc5d
noncomputable def c1073tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728840865) c1073tll c1073tlr
noncomputable def c1073trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b5419b753eaa1e001b4d805419b753e2d5066dd4f800019b75162a0a0000c09fa88000302000a0001038a878006d36
noncomputable def c1073trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaa1e0336fad0fd00066c72a1e0336fac0540006697016a66e1138b5a99b844ead6a66e113800280cdba3
noncomputable def c1073tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 698057806) c1073trl c1073trr
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2977486919649) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x337003340030000), (unpackWindows 11 3 5 0x87eab5a96b5016b543ca87d6a82d5002a00028000), c1073t⟩
theorem c1073tll_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tll.values = true := by
  decide +kernel
theorem c1073tlr_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tlr.values = true := by
  decide +kernel
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728840865) c1073tll c1073tlr (by decide +kernel) c1073tll_closed c1073tlr_closed
theorem c1073trl_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073trl.values = true := by
  decide +kernel
theorem c1073trr_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073trr.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 698057806) c1073trl c1073trr (by decide +kernel) c1073trl_closed c1073trr_closed
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2977486919649) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 25479973217
noncomputable def c1074tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f400f103fc400fd03fc03ff0000c003f00cfc0c031
noncomputable def c1074tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f0cf383fce0c3cc300e03ff4cffdcc00803ce
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1074t⟩
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tl.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tr.values = true := by
  decide +kernel
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 1032173297
noncomputable def c1075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f1c3c300c00c3c3003c3031
noncomputable def c1075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333038ccef33bccdffc700d3334c32
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1075t⟩
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tl.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tr.values = true := by
  decide +kernel
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 392173397
noncomputable def c1076t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3003cc00c300ecc33730320000cc031003c4000c000c0f0303003030cd
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c1076t⟩
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076t.values = true := by
  decide +kernel
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 1032173397
noncomputable def c1077tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc4c0f100fc4c03103330cccc003c400ccc33c0c00cc03c00030c00c0f030033c0c0cc
noncomputable def c1077tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3333300ccc33330c0cc3ccecf33b30330c338300ecc03b30cd30c3430cdcc0cb30ce
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1077t⟩
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tl.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tr.values = true := by
  decide +kernel
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 1160173397
noncomputable def c1078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ce30ccc0e3334c3203380f1c3c700c00c3c30c0c400d
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1078t⟩
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  decide +kernel
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 392173597
noncomputable def c1079tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1333c4c031003c4c0f1300f0033c000c0f03000cc0c33c
noncomputable def c1079tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc3cf30c30c3cc30c0cc3cc038330ecc33730320c03b330e
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1079t⟩
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079tl.values = true := by
  decide +kernel
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079tr.values = true := by
  decide +kernel
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 456173597
noncomputable def c1080tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c703c00c3c3003c3031
noncomputable def c1080tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330cc0e3338ccdc03430dcc34c32
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1080t⟩
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tl.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tr.values = true := by
  decide +kernel
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 520173597
noncomputable def c1081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc38cc330c8c0e0c380f1c3c703c00c3c30c0c4ccd
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1081t⟩
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  decide +kernel
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 1032173597
noncomputable def c1082tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03c0ffc33ff0c00f333f0000c0f0300cfc00ff0
noncomputable def c1082tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4cffc300c40ffc00ff303fc30ff30ffc
noncomputable def c1082tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196860) c1082tll c1082tlr
noncomputable def c1082trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ce33f3730320c038c3cd3033430cdcc3340fcd
noncomputable def c1082trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcccff30ffccc3f3303cc30f3cc3cc0ff3
noncomputable def c1082tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c1082trl c1082trr
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1082t⟩
theorem c1082tll_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082tll.values = true := by
  decide +kernel
theorem c1082tlr_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082tlr.values = true := by
  decide +kernel
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196860) c1082tll c1082tlr (by decide +kernel) c1082tll_closed c1082tlr_closed
theorem c1082trl_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082trl.values = true := by
  decide +kernel
theorem c1082trr_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082trr.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c1082trl c1082trr (by decide +kernel) c1082trl_closed c1082trr_closed
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 1096173597
noncomputable def c1083tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3031c3f03fccff303c00c3c3000f00fc
noncomputable def c1083tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333700dc334ff1c3c43f1cfc7ff1
noncomputable def c1083tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1083tll c1083tlr
noncomputable def c1083trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce3038ccef33bfcd0f373cd3f34c32
noncomputable def c1083trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcf303cf0f333cc3f3
noncomputable def c1083tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1083trl c1083trr
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1083t⟩
theorem c1083tll_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tll.values = true := by
  decide +kernel
theorem c1083tlr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tlr.values = true := by
  decide +kernel
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1083tll c1083tlr (by decide +kernel) c1083tll_closed c1083tlr_closed
theorem c1083trl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083trl.values = true := by
  decide +kernel
theorem c1083trr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083trr.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1083trl c1083trr (by decide +kernel) c1083trl_closed c1083trr_closed
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 6152197217
noncomputable def c1084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f1c3c303100c3c3003c00f1
noncomputable def c1084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bcce00ccc32c034ccdf334c0e
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1084t⟩
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tl.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tr.values = true := by
  decide +kernel
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 20552197217
noncomputable def c1085tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c3c3003c0cf0
noncomputable def c1085tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3fc7ff1c0343f1c0c40f1c3c73f1
noncomputable def c1085tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1085tll c1085tlr
noncomputable def c1085trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce30c8c0e3338fcdf3343cdcf37fcd
noncomputable def c1085trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fff3800300fc0ff
noncomputable def c1085tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1085trl c1085trr
noncomputable def c1085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1085tl c1085tr
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1085t⟩
theorem c1085tll_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tll.values = true := by
  decide +kernel
theorem c1085tlr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tlr.values = true := by
  decide +kernel
theorem c1085tl_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1085tll c1085tlr (by decide +kernel) c1085tll_closed c1085tlr_closed
theorem c1085trl_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085trl.values = true := by
  decide +kernel
theorem c1085trr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085trr.values = true := by
  decide +kernel
theorem c1085tr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1085trl c1085trr (by decide +kernel) c1085trl_closed c1085trr_closed
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1085tl c1085tr (by decide +kernel) c1085tl_closed c1085tr_closed
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 20616197217
noncomputable def c1086tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c3c3003c0cf0
noncomputable def c1086tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300dcfc4ff1ffc70f100c703103c43f1
noncomputable def c1086tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1086tll c1086tlr
noncomputable def c1086trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcceff34c32303b3cd3337ccd0f34fcd
noncomputable def c1086trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f3f3bfce000f03f
noncomputable def c1086tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1086trl c1086trr
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1086t⟩
theorem c1086tll_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tll.values = true := by
  decide +kernel
theorem c1086tlr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tlr.values = true := by
  decide +kernel
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1086tll c1086tlr (by decide +kernel) c1086tll_closed c1086tlr_closed
theorem c1086trl_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086trl.values = true := by
  decide +kernel
theorem c1086trr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086trr.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1086trl c1086trr (by decide +kernel) c1086trl_closed c1086trr_closed
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 20680197217
noncomputable def c1087tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3cf00fc33f003c30f000c0c30f0c0cf0
noncomputable def c1087tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3fc7ff1c0343f1c0c40f1c3c73f1
noncomputable def c1087tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1087tll c1087tlr
noncomputable def c1087trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333803230c8c0ecf34fcd3337ccd0f37fcd
noncomputable def c1087trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f3f3bfce000f03f
noncomputable def c1087tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1087trl c1087trr
noncomputable def c1087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1087tl c1087tr
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1087t⟩
theorem c1087tll_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tll.values = true := by
  decide +kernel
theorem c1087tlr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tlr.values = true := by
  decide +kernel
theorem c1087tl_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1087tll c1087tlr (by decide +kernel) c1087tll_closed c1087tlr_closed
theorem c1087trl_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087trl.values = true := by
  decide +kernel
theorem c1087trr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087trr.values = true := by
  decide +kernel
theorem c1087tr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1087trl c1087trr (by decide +kernel) c1087trl_closed c1087trr_closed
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1087tl c1087tr (by decide +kernel) c1087tl_closed c1087tr_closed
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 20744197217
noncomputable def c1088tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c3c3003c0cf0
noncomputable def c1088tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3fc7ff1c0343f1c0c40f1c3c73f1
noncomputable def c1088tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1088tll c1088tlr
noncomputable def c1088trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce30c8c0e3338fcdf3343cdcf37fcd
noncomputable def c1088trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fff3800300fc0ff
noncomputable def c1088tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1088trl c1088trr
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1088t⟩
theorem c1088tll_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tll.values = true := by
  decide +kernel
theorem c1088tlr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tlr.values = true := by
  decide +kernel
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1088tll c1088tlr (by decide +kernel) c1088tll_closed c1088tlr_closed
theorem c1088trl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088trl.values = true := by
  decide +kernel
theorem c1088trr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088trr.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1088trl c1088trr (by decide +kernel) c1088trl_closed c1088trr_closed
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 20872197217
noncomputable def c1089tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3cf00fc33f003c30f000c3030f0c0cf0
noncomputable def c1089tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0373f13fc7ff133c7cf1c0c40f1c3c43f1
noncomputable def c1089tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1089tll c1089tlr
noncomputable def c1089trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3338c32303bc0ecf34fcd3337ccd0f37fcd
noncomputable def c1089trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f3f3bfce000f03f
noncomputable def c1089tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1089trl c1089trr
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1089t⟩
theorem c1089tll_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tll.values = true := by
  decide +kernel
theorem c1089tlr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tlr.values = true := by
  decide +kernel
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1089tll c1089tlr (by decide +kernel) c1089tll_closed c1089tlr_closed
theorem c1089trl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089trl.values = true := by
  decide +kernel
theorem c1089trr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089trr.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1089trl c1089trr (by decide +kernel) c1089trl_closed c1089trr_closed
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 20936197217
noncomputable def c1090tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c3c3003c0cf0
noncomputable def c1090tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300dcfc4ff1ffc70f100c703103c43f1
noncomputable def c1090tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1090tll c1090tlr
noncomputable def c1090trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcceff34c32303b3cd3337ccd0f34fcd
noncomputable def c1090trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f3f3bfce000f03f
noncomputable def c1090tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1090trl c1090trr
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1090t⟩
theorem c1090tll_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tll.values = true := by
  decide +kernel
theorem c1090tlr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tlr.values = true := by
  decide +kernel
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1090tll c1090tlr (by decide +kernel) c1090tll_closed c1090tlr_closed
theorem c1090trl_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090trl.values = true := by
  decide +kernel
theorem c1090trr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090trr.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1090trl c1090trr (by decide +kernel) c1090trl_closed c1090trr_closed
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 21000197217
noncomputable def c1091tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3cf00fc33f003c30f000c0c30f0c0cf0
noncomputable def c1091tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc337ff1c0340cd0fc73f1c0c40f1c3c4ff1
noncomputable def c1091tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1091tll c1091tlr
noncomputable def c1091trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333b03230c8c0e3f37fcdf3343cdcf34032
noncomputable def c1091trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f3f3bfce000f03f
noncomputable def c1091tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1091trl c1091trr
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1091t⟩
theorem c1091tll_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tll.values = true := by
  decide +kernel
theorem c1091tlr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tlr.values = true := by
  decide +kernel
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1091tll c1091tlr (by decide +kernel) c1091tll_closed c1091tlr_closed
theorem c1091trl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091trl.values = true := by
  decide +kernel
theorem c1091trr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091trr.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1091trl c1091trr (by decide +kernel) c1091trl_closed c1091trr_closed
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 21192197217
noncomputable def c1092tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3cf00fc33f003c30f000c0c30f0c0cf0
noncomputable def c1092tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3fc7ff1c0343f1c0c40f1c3c73f1
noncomputable def c1092tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1092tll c1092tlr
noncomputable def c1092trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcceff34c32303b3cd3337ccd0f34fcd
noncomputable def c1092trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f3f3bfce00cf03f
noncomputable def c1092tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1092trl c1092trr
noncomputable def c1092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1092tl c1092tr
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1092t⟩
theorem c1092tll_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tll.values = true := by
  decide +kernel
theorem c1092tlr_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tlr.values = true := by
  decide +kernel
theorem c1092tl_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1092tll c1092tlr (by decide +kernel) c1092tll_closed c1092tlr_closed
theorem c1092trl_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092trl.values = true := by
  decide +kernel
theorem c1092trr_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092trr.values = true := by
  decide +kernel
theorem c1092tr_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1092trl c1092trr (by decide +kernel) c1092trl_closed c1092trr_closed
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1092tl c1092tr (by decide +kernel) c1092tl_closed c1092tr_closed
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 21256197217
noncomputable def c1093tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0c3c0cf000c3c3003c3cf0
noncomputable def c1093tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3fc7ff1c0343f130c40f1c3c73f1
noncomputable def c1093tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1093tll c1093tlr
noncomputable def c1093trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce30cbc323038fcdf3343cdcf37fcd
noncomputable def c1093trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f3f3bfce00cf03f
noncomputable def c1093tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1093trl c1093trr
noncomputable def c1093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1093tl c1093tr
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1093t⟩
theorem c1093tll_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tll.values = true := by
  decide +kernel
theorem c1093tlr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tlr.values = true := by
  decide +kernel
theorem c1093tl_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1093tll c1093tlr (by decide +kernel) c1093tll_closed c1093tlr_closed
theorem c1093trl_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093trl.values = true := by
  decide +kernel
theorem c1093trr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093trr.values = true := by
  decide +kernel
theorem c1093tr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1093trl c1093trr (by decide +kernel) c1093trl_closed c1093trr_closed
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1093tl c1093tr (by decide +kernel) c1093tl_closed c1093tr_closed
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 21320197217
noncomputable def c1094tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c3c3003c0cf0
noncomputable def c1094tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3fc7ff1c0343f1c0c40f1c3c73f1
noncomputable def c1094tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1094tll c1094tlr
noncomputable def c1094trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce30c8c0e3338fcdf3343cdcf37fcd
noncomputable def c1094trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fff3803300fc0ff
noncomputable def c1094tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1094trl c1094trr
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1094t⟩
theorem c1094tll_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tll.values = true := by
  decide +kernel
theorem c1094tlr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tlr.values = true := by
  decide +kernel
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1094tll c1094tlr (by decide +kernel) c1094tll_closed c1094tlr_closed
theorem c1094trl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094trl.values = true := by
  decide +kernel
theorem c1094trr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094trr.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1094trl c1094trr (by decide +kernel) c1094trl_closed c1094trr_closed
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 21384197217
noncomputable def c1095tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0c3c0cf000c3c3003c3cf0
noncomputable def c1095tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdffc700dc3373f103c70f10fc4ff1
noncomputable def c1095tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1095tll c1095tlr
noncomputable def c1095trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce3038ccef33bfcd0f373cd3f34c32
noncomputable def c1095trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f00ccc33f0cf03f
noncomputable def c1095tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1095trl c1095trr
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1095t⟩
theorem c1095tll_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tll.values = true := by
  decide +kernel
theorem c1095tlr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tlr.values = true := by
  decide +kernel
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1095tll c1095tlr (by decide +kernel) c1095tll_closed c1095tlr_closed
theorem c1095trl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095trl.values = true := by
  decide +kernel
theorem c1095trr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095trr.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1095trl c1095trr (by decide +kernel) c1095trl_closed c1095trr_closed
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 21512197217
noncomputable def c1096tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c3c3003c0cf0
noncomputable def c1096tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3fc7ff1c0343f1c0c40f1c3c73f1
noncomputable def c1096tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1096tll c1096tlr
noncomputable def c1096trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce30c8c0e3338fcdf3343cdcf37fcd
noncomputable def c1096trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fff3803300fc0ff
noncomputable def c1096tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1096trl c1096trr
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1096t⟩
theorem c1096tll_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tll.values = true := by
  decide +kernel
theorem c1096tlr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tlr.values = true := by
  decide +kernel
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1096tll c1096tlr (by decide +kernel) c1096tll_closed c1096tlr_closed
theorem c1096trl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096trl.values = true := by
  decide +kernel
theorem c1096trr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096trr.values = true := by
  decide +kernel
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1096trl c1096trr (by decide +kernel) c1096trl_closed c1096trr_closed
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 21576197217
noncomputable def c1097tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c3c3003c0cf0
noncomputable def c1097tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3fc7ff1c0343f1c0c40f1c3c73f1
noncomputable def c1097tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1097tll c1097tlr
noncomputable def c1097trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce30c8c0e3338fcdf3343cdcf37fcd
noncomputable def c1097trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fff3803300fc0ff
noncomputable def c1097tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1097trl c1097trr
noncomputable def c1097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1097tl c1097tr
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1097t⟩
theorem c1097tll_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tll.values = true := by
  decide +kernel
theorem c1097tlr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tlr.values = true := by
  decide +kernel
theorem c1097tl_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1097tll c1097tlr (by decide +kernel) c1097tll_closed c1097tlr_closed
theorem c1097trl_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097trl.values = true := by
  decide +kernel
theorem c1097trr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097trr.values = true := by
  decide +kernel
theorem c1097tr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1097trl c1097trr (by decide +kernel) c1097trl_closed c1097trr_closed
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1097tl c1097tr (by decide +kernel) c1097tl_closed c1097tr_closed
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 23048197537
noncomputable def c1098tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fc0c3f33ff0cc0f0f03cccfc00ff0000c0f0300cfc03ff0
noncomputable def c1098tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103fc43ffccfff0c031ccff00ffc00ff0c3fc0cff0cffc
noncomputable def c1098tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209148) c1098tll c1098tlr
noncomputable def c1098trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f203fc8c0f20c3cb30f203f34cfcd0c33730cd30f373032
noncomputable def c1098trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ffc03ffc0ffc0fffc00fcc03f0c03833ce0ff3b00ff
noncomputable def c1098tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1098trl c1098trr
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1098t⟩
theorem c1098tll_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098tll.values = true := by
  decide +kernel
theorem c1098tlr_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098tlr.values = true := by
  decide +kernel
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209148) c1098tll c1098tlr (by decide +kernel) c1098tll_closed c1098tlr_closed
theorem c1098trl_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098trl.values = true := by
  decide +kernel
theorem c1098trr_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098trr.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1098trl c1098trr (by decide +kernel) c1098trl_closed c1098trr_closed
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 23048197597
noncomputable def c1099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c83cd30c80cd03c70f13337ffcf3f0ffcf0f0030f0c0c3c33f3031
noncomputable def c1099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fff3ffc3ff03f03fccffcf38c0e0f3b3f233c83f23fc803f
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1099t⟩
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tl.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tr.values = true := by
  decide +kernel
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 24840197217
noncomputable def c1100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330f03f303830ecc3b0f1333703100c3c3003c4c32
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1100t⟩
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  decide +kernel
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 25416197217
noncomputable def c1101tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f100c3c30c0c70f1
noncomputable def c1101tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e3f37fcd30c83cdc334ccdf3373cd
noncomputable def c1101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1101tll c1101tlr
noncomputable def c1101trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c3cccf3f3cc033f338fceff380f3
noncomputable def c1101trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f3fcfff300fc0ff
noncomputable def c1101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c1101trl c1101trr
noncomputable def c1101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1101tl c1101tr
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1101t⟩
theorem c1101tll_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tll.values = true := by
  decide +kernel
theorem c1101tlr_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tlr.values = true := by
  decide +kernel
theorem c1101tl_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1101tll c1101tlr (by decide +kernel) c1101tll_closed c1101tlr_closed
theorem c1101trl_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101trl.values = true := by
  decide +kernel
theorem c1101trr_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101trr.values = true := by
  decide +kernel
theorem c1101tr_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c1101trl c1101trr (by decide +kernel) c1101trl_closed c1101trr_closed
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1101tl c1101tr (by decide +kernel) c1101tl_closed c1101tr_closed
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 72213297
noncomputable def c1102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030cc32c3c4ccd303b30cc0c400c00c3c300c300f1
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1102t⟩
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  decide +kernel
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 136213297
noncomputable def c1103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7f0cc0c40f10c3330c00c3030f0c0f0c
noncomputable def c1103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3303bc0e030fccdf3c400d3334c32
noncomputable def c1103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1103tl c1103tr
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1103t⟩
theorem c1103tl_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tl.values = true := by
  decide +kernel
theorem c1103tr_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tr.values = true := by
  decide +kernel
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1103tl c1103tr (by decide +kernel) c1103tl_closed c1103tr_closed
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 200213297
noncomputable def c1104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e030cc32c3c4ccd0038031c0c430c00c3c30cc300f1
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1104t⟩
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  decide +kernel
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 392213297
noncomputable def c1105tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f1033c400f1f0c30c031303c7c33000c300330000c0f03030cc0c30c
noncomputable def c1105tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3c030cf30ecc038330efcc3b30cdcc0cbfcf1cf3c4fcf10c334300e
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1105t⟩
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tl.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tr.values = true := by
  decide +kernel
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 456213297
noncomputable def c1106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33313cc7c31c0c4c310cc730c3c33c0c00c3c300c33f0c
noncomputable def c1106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c3f3c8c0ec00cc32f0c8ccd03c70f1f334cf2
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1106t⟩
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tl.values = true := by
  decide +kernel
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tr.values = true := by
  decide +kernel
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 520213297
noncomputable def c1107tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9aa600232a005500767142aa600232a0000433018000000000601453800018054ce00006000005b30180
noncomputable def c1107tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9aa76cc32a0002db30ca82aa76cc32a0aa9c330ca82aa68cc32a26a9a330ca8000b0cc32a26a9c330ca8
noncomputable def c1107tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 707988648) c1107tlll c1107tllr
noncomputable def c1107tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca066a68003dd001540000a05535007674c2aa63ddb2a26a98f76ca8015401d9d30aa68003dd0
noncomputable def c1107tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15401eecd66a98003b1d54d40002684aa28003b1d54d4000103400066198150001bb66054aa98003b1d
noncomputable def c1107tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106967681) c1107tlrl c1107tlrr
noncomputable def c1107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 687303848) c1107tll c1107tlr
noncomputable def c1107trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x54d404661355356ed99c10154046613553566199c10154046670553501199c1015598667040556ed99c1
noncomputable def c1107trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa8cc143a6a98000382000a0001439535007b9d954d598661340556ed984d54d5bb66134aa28000382
noncomputable def c1107trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22924073037) c1107trll c1107trlr
noncomputable def c1107trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9a9c000e96e6a9800356e2a9c000e96caa98f765662aa76cc159a6a9db305669aa63dd9598aa9c3305662aa68cc159a6a9a3305662aa60021598002db3050e015401d1ae953500746ba9aa6002159a6a9c330566
noncomputable def c1107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741541134) c1107trl c1107trr
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457336597301) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1ef76ce61902323ddad984330466000200018000), (unpackWindows 7 3 5 0x1354caa9aa6a015455140028000), c1107t⟩
theorem c1107tlll_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tlll.values = true := by
  decide +kernel
theorem c1107tllr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tllr.values = true := by
  decide +kernel
theorem c1107tll_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 707988648) c1107tlll c1107tllr (by decide +kernel) c1107tlll_closed c1107tllr_closed
theorem c1107tlrl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tlrl.values = true := by
  decide +kernel
theorem c1107tlrr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tlrr.values = true := by
  decide +kernel
theorem c1107tlr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106967681) c1107tlrl c1107tlrr (by decide +kernel) c1107tlrl_closed c1107tlrr_closed
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 687303848) c1107tll c1107tlr (by decide +kernel) c1107tll_closed c1107tlr_closed
theorem c1107trll_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trll.values = true := by
  decide +kernel
theorem c1107trlr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trlr.values = true := by
  decide +kernel
theorem c1107trl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22924073037) c1107trll c1107trlr (by decide +kernel) c1107trll_closed c1107trlr_closed
theorem c1107trr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trr.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741541134) c1107trl c1107trr (by decide +kernel) c1107trl_closed c1107trr_closed
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457336597301) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1108M : Machine 4 := unpackMachine4 712213297
noncomputable def c1108tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3030ccc030030cfccc333303ccc0300cf0cc3033030cc0f030000c3303000cc03330
noncomputable def c1108tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf1333c7ccf1033c4c0f1f03c70cf1003c7f30c300c7330cf0c30330c3cc3300f1
noncomputable def c1108tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c1108tll c1108tlr
noncomputable def c1108trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330323f337fccd0f334cccdf33373ccd0333430cdcc334c0cd3f3c7fcf1f03370ccd
noncomputable def c1108trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333cfccf3033ccc0f3f03cf0cf3003cff30e300cf330ecc038330e3cc3b00f3
noncomputable def c1108tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1108trl c1108trr
noncomputable def c1108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c1108tl c1108tr
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1108t⟩
theorem c1108tll_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tll.values = true := by
  decide +kernel
theorem c1108tlr_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tlr.values = true := by
  decide +kernel
theorem c1108tl_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c1108tll c1108tlr (by decide +kernel) c1108tll_closed c1108tlr_closed
theorem c1108trl_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108trl.values = true := by
  decide +kernel
theorem c1108trr_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108trr.values = true := by
  decide +kernel
theorem c1108tr_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1108trl c1108trr (by decide +kernel) c1108trl_closed c1108trr_closed
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c1108tl c1108tr (by decide +kernel) c1108tl_closed c1108tr_closed
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 776213297
noncomputable def c1109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4f0cfc33031c03030c00c3c30003330c
noncomputable def c1109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccc0e00cc0f3f334c32c3c4c0d3337c32
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1109t⟩
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tl.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tr.values = true := by
  decide +kernel
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 840213297
noncomputable def c1110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e03cf0f13334c32cc3303100c3c300c300f1
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1110t⟩
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  decide +kernel
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 1032213297
noncomputable def c1111tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c3ccc003f030fc03330000c0f03000cc33330
noncomputable def c1111tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cd03fc43ff1cffc40cf1300c400f1303c4ccf1
noncomputable def c1111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c1111tll c1111tlr
noncomputable def c1111trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300e0f3373ccdcc0c8cccd0c33730cd03337cccd
noncomputable def c1111trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33cf00f3033ccf3ce0cc3b330e0cf3800f3
noncomputable def c1111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c1111trl c1111trr
noncomputable def c1111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c1111tl c1111tr
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 5 3 2 0xfcc3300), c1111t⟩
theorem c1111tll_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tll.values = true := by
  decide +kernel
theorem c1111tlr_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tlr.values = true := by
  decide +kernel
theorem c1111tl_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c1111tll c1111tlr (by decide +kernel) c1111tll_closed c1111tlr_closed
theorem c1111trl_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111trl.values = true := by
  decide +kernel
theorem c1111trr_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111trr.values = true := by
  decide +kernel
theorem c1111tr_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c1111trl c1111trr (by decide +kernel) c1111trl_closed c1111trr_closed
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c1111tl c1111tr (by decide +kernel) c1111tl_closed c1111tr_closed
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 1096213297
noncomputable def c1112tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccc3f3300ccc3fc3000cc33330cf0c3f0300f0c33030000c030303c0c0fc30
noncomputable def c1112tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf0cf3c33f30cccc30f30c03c30c30cf0c30fc0c3f3c0f00c00c30330c
noncomputable def c1112tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61680) c1112tlll c1112tllr
noncomputable def c1112tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf1f33c7f0f1f03c4f0f1033c7c331003c7cc31f00c4cc3130cc4c0f1
noncomputable def c1112tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00df0034cff1fcfc40ff1f3fc433f1ccfc4c3f1ff3c403f1f0fc4f3f1
noncomputable def c1112tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c1112tlrl c1112tlrr
noncomputable def c1112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1112tll c1112tlr
noncomputable def c1112trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf33343ccd03334f0cdfc334cccd0c334c0cdf0337c30df3034c30d0033730cd
noncomputable def c1112trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f00e0f038300ecc3cb3cf2cc03b3032cf0c833cd3f337fccdccf373332
noncomputable def c1112trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c1112trll c1112trlr
noncomputable def c1112trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcce0cf3b3ccefc3383cce3f33830cecc33b330eff038330efcc38f0ce
noncomputable def c1112trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3c0fccccf3033cf0cf3f33cf00f3303cfc333f00cfcc33003cfc0f3
noncomputable def c1112trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1112trrl c1112trrr
noncomputable def c1112tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211982) c1112trl c1112trr
noncomputable def c1112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c1112tl c1112tr
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 7 3 2 0x3f3f30fc300), c1112t⟩
theorem c1112tlll_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tlll.values = true := by
  decide +kernel
theorem c1112tllr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tllr.values = true := by
  decide +kernel
theorem c1112tll_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61680) c1112tlll c1112tllr (by decide +kernel) c1112tlll_closed c1112tllr_closed
theorem c1112tlrl_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tlrl.values = true := by
  decide +kernel
theorem c1112tlrr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tlrr.values = true := by
  decide +kernel
theorem c1112tlr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c1112tlrl c1112tlrr (by decide +kernel) c1112tlrl_closed c1112tlrr_closed
theorem c1112tl_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1112tll c1112tlr (by decide +kernel) c1112tll_closed c1112tlr_closed
theorem c1112trll_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112trll.values = true := by
  decide +kernel
theorem c1112trlr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112trlr.values = true := by
  decide +kernel
theorem c1112trl_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c1112trll c1112trlr (by decide +kernel) c1112trll_closed c1112trlr_closed
theorem c1112trrl_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112trrl.values = true := by
  decide +kernel
theorem c1112trrr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112trrr.values = true := by
  decide +kernel
theorem c1112trr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1112trrl c1112trrr (by decide +kernel) c1112trrl_closed c1112trrr_closed
theorem c1112tr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211982) c1112trl c1112trr (by decide +kernel) c1112trl_closed c1112trr_closed
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c1112tl c1112tr (by decide +kernel) c1112tl_closed c1112tr_closed
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 72213397
noncomputable def c1113tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cf1033c43cf1303c4c031003c7c0f130c33c33000c300330000c0f03030cc3c30c
noncomputable def c1113tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f00ffc030f00ff30e0300f3c030cc38300ecc03b30cdff3c430cdcc0c8f30e
noncomputable def c1113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c1113tl c1113tr
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1113t⟩
theorem c1113tl_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tl.values = true := by
  decide +kernel
theorem c1113tr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tr.values = true := by
  decide +kernel
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c1113tl c1113tr (by decide +kernel) c1113tl_closed c1113tr_closed
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 200213397
noncomputable def c1114tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2a330ca8015401d9c50aaa8008ca8aaaa00232a00004330180000000006014538000180554e00006000005bb0180
noncomputable def c1114tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x155500767542aab6ec32a2aaadbb0ca8015401d9d52aaac330ca8aaaa8cc32a0002c330ca82aab0cc32a0002dbb0ca8
noncomputable def c1114tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732999912616) c1114tlll c1114tllr
noncomputable def c1114tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1555000040d0000000ca0400066032810001d80ca06aaa8e76ee8ae9a000e7600028e76ee82aaa39dbba00550000281
noncomputable def c1114tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x557401cecd55550000aa1017401cecd4aaa8003b1d0001d8660540004edd8152a8a000ec76aaa8003b1d
noncomputable def c1114tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107059221) c1114tlrl c1114tlrr
noncomputable def c1114tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 800608762328) c1114tll c1114tlr
noncomputable def c1114trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1555011985501553b76b055554eddac1015404661540557619ac155540466b040556619ac155559866b055557619ac1
noncomputable def c1114trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2800050e555401ceb64aa28000382aaaa0000e080554edd8555555986615405576198555555d8661555554edd855
noncomputable def c1114trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22924073045) c1114trll c1114trlr
noncomputable def c1114trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aaaa3305662aaa002159aaaa80085662aaa8cc159955d00766ba000b0cc1438002dbb050e017401d9aeaaaa800354e
noncomputable def c1114trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaaaa3b3b4ac0028eced2b2aaa3b3b4acaaa8e76576aaab0cc1598aaadbb0566aaab6ec159aaaa8e76576
noncomputable def c1114trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733033465190) c1114trrl c1114trrr
noncomputable def c1114tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 707986702) c1114trl c1114trr
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22818167489) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4eddec33986408c8e7600ec01cedd84330466000200018000), (unpackWindows 9 3 5 0x2aba01755554aaaaaaa015455140028000), c1114t⟩
theorem c1114tlll_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tlll.values = true := by
  decide +kernel
theorem c1114tllr_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tllr.values = true := by
  decide +kernel
theorem c1114tll_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732999912616) c1114tlll c1114tllr (by decide +kernel) c1114tlll_closed c1114tllr_closed
theorem c1114tlrl_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tlrl.values = true := by
  decide +kernel
theorem c1114tlrr_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tlrr.values = true := by
  decide +kernel
theorem c1114tlr_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107059221) c1114tlrl c1114tlrr (by decide +kernel) c1114tlrl_closed c1114tlrr_closed
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 800608762328) c1114tll c1114tlr (by decide +kernel) c1114tll_closed c1114tlr_closed
theorem c1114trll_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114trll.values = true := by
  decide +kernel
theorem c1114trlr_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114trlr.values = true := by
  decide +kernel
theorem c1114trl_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22924073045) c1114trll c1114trlr (by decide +kernel) c1114trll_closed c1114trlr_closed
theorem c1114trrl_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114trrl.values = true := by
  decide +kernel
theorem c1114trrr_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114trrr.values = true := by
  decide +kernel
theorem c1114trr_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733033465190) c1114trrl c1114trrr (by decide +kernel) c1114trrl_closed c1114trrr_closed
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 707986702) c1114trl c1114trr (by decide +kernel) c1114trl_closed c1114trr_closed
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22818167489) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 392213397
noncomputable def c1115tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca05576d60eac80154eac1d700550000281015401c1c5000041d2714000000006014538000180000127206015768e0eac8
noncomputable def c1115tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb583a4acaabc1d26ba0000e93900c0028e0e92b2a8a0000e08002800050e2a8a000e0740553a4eba12aaf07560d4002c9c850e
noncomputable def c1115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59781761) c1115tl c1115tr
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x20eac1d2756001c1d27560e1c1d27200018000), (unpackWindows 5 3 5 0x1557015455140028000), c1115t⟩
theorem c1115tl_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tl.values = true := by
  decide +kernel
theorem c1115tr_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tr.values = true := by
  decide +kernel
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59781761) c1115tl c1115tr (by decide +kernel) c1115tl_closed c1115tr_closed
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 456213397
noncomputable def c1116tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x51c328100012651c54054497264401500000a040000003281015001c985111b80725b00000000060105380001800000ca3860111bc9725b0
noncomputable def c1116tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab93288ca888e4cbd22a22b932f480028e4ca232a0a0000e08002800040e015126522e4a888e4b95d2a22b92e574002b28e40e
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722225608989) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x24ca497200e4ca397260e4c5c96392c0018000), (unpackWindows 5 3 5 0x1511015054140028000), c1116t⟩
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116tl.values = true := by
  decide +kernel
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116tr.values = true := by
  decide +kernel
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722225608989) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 712213397
noncomputable def c1117tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4ccf1300c400f1303c4f33000c300330000c0f0300ccc0c30c
noncomputable def c1117tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cf3c330cc3b330e030cf30320c0383ccdcc3340ccdcf337300e
noncomputable def c1117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1117tl c1117tr
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1117t⟩
theorem c1117tl_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tl.values = true := by
  decide +kernel
theorem c1117tr_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tr.values = true := by
  decide +kernel
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1117tl c1117tr (by decide +kernel) c1117tl_closed c1117tr_closed
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 1160213397
noncomputable def c1118tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa898071a2d0000cd5ca04a828003a1d01500000a051358e318d044d718c6340000000328144d6000e3400540e3464c015118d193005400746140000000060105380001800001466aee113580718d0
noncomputable def c1118tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa3a3328c002c68cca32a2718d16c8a8980745b22a2638d16c8002d19a45e000a0001038054468c9e92a0a0000e08007468cd652a2718c68b40070e8cd6501503a327a40005199716
noncomputable def c1118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724119525933) c1118tl c1118tr
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1466a31a0e3400e918c471880718d183a300018000), (unpackWindows 5 3 5 0x1513015054140028000), c1118t⟩
theorem c1118tl_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tl.values = true := by
  decide +kernel
theorem c1118tr_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tr.values = true := by
  decide +kernel
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724119525933) c1118tl c1118tr (by decide +kernel) c1118tl_closed c1118tr_closed
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 72213497
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3cfcf3031c0f033c00c3030f0c333c
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30fc0e300ccc3f334c3233c7cf13334c0e
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 136213497
noncomputable def c1120tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33c303f0c3fc303c0c3f030000c03030cc0c03c30
noncomputable def c1120tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cf0fc3c00cf0c33c3c3c0fcf0cccc0f330fccc0f03c
noncomputable def c1120tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13104) c1120tlll c1120tllr
noncomputable def c1120tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf30c4c031f00c4cc3103cf0cf3ccccf0f33cfccf3cf3c
noncomputable def c1120tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33037ccf130037c00df03c40cf1f0cc400f1303c4ccf1
noncomputable def c1120tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c1120tlrl c1120tlrr
noncomputable def c1120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c1120tll c1120tlr
noncomputable def c1120trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333730cd3c337f0cd30337c0cd30c37c30d0033430cd
noncomputable def c1120trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccccb33cdcc0cb3c323f337fccdf33343ccdcf33433cd
noncomputable def c1120trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1120trll c1120trlr
noncomputable def c1120trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc0f330efc00ffc030f03b3c0ecf3c8300ecc038330e
noncomputable def c1120trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c33f30ffcc30cf0c3cc3cc30cf0c3fc30f3cc3
noncomputable def c1120trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12483) c1120trrl c1120trrr
noncomputable def c1120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1120trl c1120trr
noncomputable def c1120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248845) c1120tl c1120tr
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 7 3 2 0x3f3f30fc300), c1120t⟩
theorem c1120tlll_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tlll.values = true := by
  decide +kernel
theorem c1120tllr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tllr.values = true := by
  decide +kernel
theorem c1120tll_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13104) c1120tlll c1120tllr (by decide +kernel) c1120tlll_closed c1120tllr_closed
theorem c1120tlrl_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tlrl.values = true := by
  decide +kernel
theorem c1120tlrr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tlrr.values = true := by
  decide +kernel
theorem c1120tlr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c1120tlrl c1120tlrr (by decide +kernel) c1120tlrl_closed c1120tlrr_closed
theorem c1120tl_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c1120tll c1120tlr (by decide +kernel) c1120tll_closed c1120tlr_closed
theorem c1120trll_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120trll.values = true := by
  decide +kernel
theorem c1120trlr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120trlr.values = true := by
  decide +kernel
theorem c1120trl_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1120trll c1120trlr (by decide +kernel) c1120trll_closed c1120trlr_closed
theorem c1120trrl_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120trrl.values = true := by
  decide +kernel
theorem c1120trrr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120trrr.values = true := by
  decide +kernel
theorem c1120trr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12483) c1120trrl c1120trrr (by decide +kernel) c1120trrl_closed c1120trrr_closed
theorem c1120tr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1120trl c1120trr (by decide +kernel) c1120trl_closed c1120trr_closed
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248845) c1120tl c1120tr (by decide +kernel) c1120tl_closed c1120tr_closed
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 200213497
noncomputable def c1121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e330cc32c3c4ccdc038031c0c433c00c3c30ccf00f1
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1121t⟩
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  decide +kernel
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 392213497
noncomputable def c1122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e330f0f13334c32ccf303100c3c300cf00f1
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1122t⟩
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  decide +kernel
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 456213497
noncomputable def c1123tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x53157d639d3054c55f58e74c1531559639d3000015658e74c0531559639d3000015f58e74c0c56100000b0c0053000da4450000039d483000000000000c00c147000003000000127520c0000050d639d30
noncomputable def c1123tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x3153087da4550014c89f6915400532258e4550c54c896391540053087da4551531549d49d3000530858e4550000549d49d3014c54e75274c1531539d49d3014c55275274c0c54c21639154
noncomputable def c1123tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22445071664) c1123tlll c1123tllr
noncomputable def c1123tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x58e7521500001d49d485400000000c50154c54088e6610014c0000050100001d483140453150083998454c54020e6610c56100020b7c3158400087d60c56100089f583158400222df0531502239984
noncomputable def c1123tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x53225963914c54c89658e450053000d63914014c21658e453153085963914c54c896595393153087d654e4c54c0035953931584000838b4c56100088e2d31530859654e4c54c89f59539
noncomputable def c1123tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91280939997725) c1123tlrl c1123tlrr
noncomputable def c1123tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 216932522824020) c1123tll c1123tlr
noncomputable def c1123trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x531500858e6554c5402163994014c7527525500531639d4954c54c58e7525531531d49d4954c54c58e7554900531d49d5524c54c89f58e453153087d63914014c89f58e4500531639d5524c54c75275549
noncomputable def c1123trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x54c540216856953150225a15a00014e7523038000549d48c0e54c540003856953150227da8514c1400001c0953150087da8554c540896399453150087da8514c54089f6a14000500000c0e
noncomputable def c1123trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91349695434341) c1123trll c1123trlr
noncomputable def c1123trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x54c55275231d9584b0000080314c54e75231d9531539d48c7614c55275231d9531559638c7614c55f58e31d953150d638c7654c54089f856853150d638c7614c55658e31d953157d638c76
noncomputable def c1123trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x54c44089f59ad584b0000228b14c44021f59ad53110087d66b14c44089f59ad53110225963b31564002258ed53110085963b31564000858ec53110085963b14c44089658ec53110000d66b
noncomputable def c1123trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 378554122510883) c1123trrl c1123trrr
noncomputable def c1123tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 372824645034330) c1123trl c1123trr
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1426498883141) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 6 0x88089f0087dd49d58e74089689f5887d68965885960085800d649d48e7527d639658e0d63800080000c0000), (unpackWindows 8 3 6 0x31585531514c54c54c005305305000140000), c1123t⟩
theorem c1123tlll_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tlll.values = true := by
  decide +kernel
theorem c1123tllr_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tllr.values = true := by
  decide +kernel
theorem c1123tll_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22445071664) c1123tlll c1123tllr (by decide +kernel) c1123tlll_closed c1123tllr_closed
theorem c1123tlrl_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tlrl.values = true := by
  decide +kernel
theorem c1123tlrr_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tlrr.values = true := by
  decide +kernel
theorem c1123tlr_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91280939997725) c1123tlrl c1123tlrr (by decide +kernel) c1123tlrl_closed c1123tlrr_closed
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 216932522824020) c1123tll c1123tlr (by decide +kernel) c1123tll_closed c1123tlr_closed
theorem c1123trll_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123trll.values = true := by
  decide +kernel
theorem c1123trlr_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123trlr.values = true := by
  decide +kernel
theorem c1123trl_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91349695434341) c1123trll c1123trlr (by decide +kernel) c1123trll_closed c1123trlr_closed
theorem c1123trrl_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123trrl.values = true := by
  decide +kernel
theorem c1123trrr_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123trrr.values = true := by
  decide +kernel
theorem c1123trr_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 378554122510883) c1123trrl c1123trrr (by decide +kernel) c1123trrl_closed c1123trrr_closed
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 372824645034330) c1123trl c1123trr (by decide +kernel) c1123trl_closed c1123trr_closed
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1426498883141) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 520213497
noncomputable def c1124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330e330cc0e3334c320c3b03103c433c00c3c30ccf30f1
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1124t⟩
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  decide +kernel
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 712213497
noncomputable def c1125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c4f3cfcf033c00c3c30f0f333c
noncomputable def c1125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccc32c3c4ccdf334c0e
noncomputable def c1125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1125tl c1125tr
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1125t⟩
theorem c1125tl_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tl.values = true := by
  decide +kernel
theorem c1125tr_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tr.values = true := by
  decide +kernel
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1125tl c1125tr (by decide +kernel) c1125tl_closed c1125tr_closed
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 776213497
noncomputable def c1126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4f3cfcf3031f0f033c00c3c3030f333c
noncomputable def c1126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc0ef0cccf3f334c32c3c7c0d3337c32
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1126t⟩
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tl.values = true := by
  decide +kernel
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tr.values = true := by
  decide +kernel
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 840213497
noncomputable def c1127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc0e33ccc323337ccd30380f1fcf3031ccf0030f0c033c3cf30f1
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1127t⟩
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127t.values = true := by
  decide +kernel
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 1096213497
noncomputable def c1128tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb0cc32a0aa9b330ca89aa6ccc32a26a9a330ca8000a8cc32a0aa9a330ca8000accc32a0aa98eacca8015401d9e500028eacca80000ccc06000000000180514e0000601533800018000010cc06026a98eacca8
noncomputable def c1128tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x54d401d66c66a98003b1d54d40002684aa28003b1d0001566605400066198152aa6000ec74000660328101540000a0400000032812aa600233a26a9c330ca8015401d9f3153500767cc9aa600233a153d000040d
noncomputable def c1128tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732765031592) c1128tll c1128tlr
noncomputable def c1128trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa0001438aa280003829aa60000e08055661984d01555666135535559984d54d59866134055011984d0155986670553566199c101555666705535007563d0154046670553501199c154d55666705535011984d
noncomputable def c1128trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x26a78003adb9aa70cc1598aa78003adb9aa6ccc159a6a9a3305662aa6ccc1598aa9c3305669aa63ab159a6a980085662aa63ab159a6a98003d56000accc1438002c33050e2aa60021598aa9a330566
noncomputable def c1128tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 707986702) c1128trl c1128trr
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817494589) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19866acc811900eb0cc199823301d5800200018000), (unpackWindows 7 3 5 0x1354caa9aa6a015455140028000), c1128t⟩
theorem c1128tll_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tll.values = true := by
  decide +kernel
theorem c1128tlr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tlr.values = true := by
  decide +kernel
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732765031592) c1128tll c1128tlr (by decide +kernel) c1128tll_closed c1128tlr_closed
theorem c1128trl_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128trl.values = true := by
  decide +kernel
theorem c1128trr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128trr.values = true := by
  decide +kernel
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 707986702) c1128trl c1128trr (by decide +kernel) c1128trl_closed c1128trr_closed
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817494589) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 1160213497
noncomputable def c1129tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c43cf1cf3c7c0f1003c4c0f1033c7c33c00cf0c33c30cc000303c0c00330f0cc0c031
noncomputable def c1129tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330f3f0f3830f300f38f30efcc38c3cecc03b30320c03830cd0033700cdcc334330e
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1129t⟩
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129tl.values = true := by
  decide +kernel
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129tr.values = true := by
  decide +kernel
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 72213597
noncomputable def c1130t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc3cf30c300ecc33730320330cc031003c4033c000c0f03030cf030cd
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1130t⟩
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 2) c1130t.values = true := by
  decide +kernel
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 200213597
noncomputable def c1131tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33400f1c03c430cdc0cf0c33c000c0f03000cf0c031
noncomputable def c1131tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc3c330cccc30f30cc30e0c038030ec0c380cc3
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c1131t⟩
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tl.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tr.values = true := by
  decide +kernel
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 392213597
noncomputable def c1132tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c400f1303c40cf100cf0c33c000c0f03000cc0c031
noncomputable def c1132tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc3ccc380cc30f30f300ecc33730320c038330e
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1132t⟩
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tl.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tr.values = true := by
  decide +kernel
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 520213597
noncomputable def c1133tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d7500038c9001c3936f4400000032812a0a000e476282800391d545001c9a500540000281000000006010538000180015001c9a515140000281
noncomputable def c1133tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbaa2393688d4eb807253675d526d1d180028e4da23baa2000103800049b47162a0a0000e0a2828000382000a00010380eb8072536
noncomputable def c1133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3205939649489) c1133tl c1133tr
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe439340018000), (unpackWindows 12 3 5 0x53ae075eea8dd4e001ceba951400a88a0a54140028000), c1133t⟩
theorem c1133tl_closed : every (GhostNGram.checkLocal c1133M c1133S 2) c1133tl.values = true := by
  decide +kernel
theorem c1133tr_closed : every (GhostNGram.checkLocal c1133M c1133S 2) c1133tr.values = true := by
  decide +kernel
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 2) c1133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3205939649489) c1133tl c1133tr (by decide +kernel) c1133tl_closed c1133tr_closed
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 840213597
noncomputable def c1134tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cdcc33400f1303c7c0f130cf3c33c000c0f03000cf0c031
noncomputable def c1134tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3cc3cf3cf3ccfcf33cc3bf30e0c03b300e0cc380cf3
noncomputable def c1134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1134tl c1134tr
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1134t⟩
theorem c1134tl_closed : every (GhostNGram.checkLocal c1134M c1134S 2) c1134tl.values = true := by
  decide +kernel
theorem c1134tr_closed : every (GhostNGram.checkLocal c1134M c1134S 2) c1134tr.values = true := by
  decide +kernel
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 2) c1134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1134tl c1134tr (by decide +kernel) c1134tl_closed c1134tr_closed
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 1032213597
noncomputable def c1135tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x65f9794000b0bc2ea1535007479464d401d1e5000051f979400010bc06000006af0180000000006014538000180000197a46000550074794
noncomputable def c1135tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aa747eaec0002e5faba82aa70bc2ec26a9c2f0bb02aa7abc2ea26a9eaf0ba89aa70bc2ea26c9c2f0ba8000babc2ea26c9eaf0ba8
noncomputable def c1135tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732764769192) c1135tlll c1135tllr
noncomputable def c1135tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x54d997e5f3005565f97cc54d597e5f3193565f97cc54d547e5f3193551f97cc2aa797eaec26a9e5fabb0015547e5f3153651f97cc
noncomputable def c1135tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x155785e704aa28003a1d9a8a000e8740553f2fd250001780ca040005e1781564d40000a0400000032810000f48ca040003f57815
noncomputable def c1135tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014401) c1135tlrl c1135tlrr
noncomputable def c1135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656925887408) c1135tll c1135tlr
noncomputable def c1135trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x54d8000e7440553f5784d54d4fd5e1359353f5784d54d5785e1359355e1784d0154fd5e7055353f579c10155785e1355365e1784d
noncomputable def c1135trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbabc143a6c9800050e000b97a5438002c2f050e2a8a0000e0a6a2800038254d8fcbf5955350e8f9e954d4fcbe7a4002800050e
noncomputable def c1135trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457619795301) c1135trll c1135trlr
noncomputable def c1135trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9aa797e9578aa9d1fa55e9aa747e9578aa9e5fa55e9aa70bc1578aa9eaf055e9aa747e58fa6a9e5f963e2aa70bc157a6a9eaf055e
noncomputable def c1135trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9aa6fcbf2ce6a9bf2fcab9b26fcbf2acaa9bf2fcb39b263a3f2ac002bf2fcab000a3a3f2acaa98e8fcab9aa63a3f2acaa9bf2fcab
noncomputable def c1135trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66253955) c1135trrl c1135trrr
noncomputable def c1135tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656840402494) c1135trl c1135trr
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457434753473) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x32fd51facbf347e5fabde1700e9abc21783f2f1d1f97a40018000), (unpackWindows 11 3 5 0x1364e6a9955354d8c9a953500aa9a8a55140028000), c1135t⟩
theorem c1135tlll_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tlll.values = true := by
  decide +kernel
theorem c1135tllr_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tllr.values = true := by
  decide +kernel
theorem c1135tll_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732764769192) c1135tlll c1135tllr (by decide +kernel) c1135tlll_closed c1135tllr_closed
theorem c1135tlrl_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tlrl.values = true := by
  decide +kernel
theorem c1135tlrr_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tlrr.values = true := by
  decide +kernel
theorem c1135tlr_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014401) c1135tlrl c1135tlrr (by decide +kernel) c1135tlrl_closed c1135tlrr_closed
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656925887408) c1135tll c1135tlr (by decide +kernel) c1135tll_closed c1135tlr_closed
theorem c1135trll_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135trll.values = true := by
  decide +kernel
theorem c1135trlr_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135trlr.values = true := by
  decide +kernel
theorem c1135trl_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457619795301) c1135trll c1135trlr (by decide +kernel) c1135trll_closed c1135trlr_closed
theorem c1135trrl_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135trrl.values = true := by
  decide +kernel
theorem c1135trrr_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135trrr.values = true := by
  decide +kernel
theorem c1135trr_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66253955) c1135trrl c1135trrr (by decide +kernel) c1135trrl_closed c1135trrr_closed
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656840402494) c1135trl c1135trr (by decide +kernel) c1135trl_closed c1135trr_closed
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457434753473) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 1160213597
noncomputable def c1136tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x111500038c92a22dd56ea6e88b755ba92a0a000e47400000032810000dd54a06282800391d01500000a0400049baab8445526eaae00540072694000000006010538000180545001c9a515140000281
noncomputable def c1136tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x22a88e4dca3446f26e91580028e4dca3445526e5d18a888072536ba2201c94d8002c9ba4568aa2000103a2828000382000a000103a3740e4d8e98a9c39375940540e4d8e92a0a0000e0800049b9716
noncomputable def c1136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1894047077) c1136tl c1136tr
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x49ba00e439340018000), (unpackWindows 12 3 5 0x446f1546e88951144551ba151400a88a0a54140028000), c1136t⟩
theorem c1136tl_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tl.values = true := by
  decide +kernel
theorem c1136tr_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tr.values = true := by
  decide +kernel
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1894047077) c1136tl c1136tr (by decide +kernel) c1136tl_closed c1136tr_closed
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 8221217
noncomputable def c1137tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15e36b5b00b3780036c0015e01b5b00057b5b06a8000000006010538000180015e36c1aa0057c1b06a8
noncomputable def c1137tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15001c1454000360a2810000d8294540000003281015f06b5b00057b60d6c001500000a04000414a281
noncomputable def c1137tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23544387264) c1137tll c1137tlr
noncomputable def c1137tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb06c1ea80028db07aa000ad6c1ea8002b60a7aa2a0a0000e08002800040e016601c1ea8002b60d83d000ad6b60f4002c1ad83d016601b60f400041b05152a0a000e0740028e0a9a1000a36b60f40028db054d
noncomputable def c1137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56296725) c1137tl c1137tr
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8360d6c06d800706c1b06b5ad68dad00dad8280018000), (unpackWindows 5 3 5 0xb3015054140028000), c1137t⟩
theorem c1137tll_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137tll.values = true := by
  decide +kernel
theorem c1137tlr_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137tlr.values = true := by
  decide +kernel
theorem c1137tl_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23544387264) c1137tll c1137tlr (by decide +kernel) c1137tll_closed c1137tlr_closed
theorem c1137tr_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137tr.values = true := by
  decide +kernel
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56296725) c1137tl c1137tr (by decide +kernel) c1137tl_closed c1137tr_closed
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 8229217
noncomputable def c1138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc38c32303830e03c70f100c3c30c0c4ccd
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1138t⟩
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  decide +kernel
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 1352237217
noncomputable def c1139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc4cf1f3c73f103c70f0c0c7c3000c303003c30f1
noncomputable def c1139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30f300fc03cc3fc0e3338c323337ccd303bcce
noncomputable def c1139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1139tl c1139tr
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1139t⟩
theorem c1139tl_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tl.values = true := by
  decide +kernel
theorem c1139tr_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tr.values = true := by
  decide +kernel
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1139tl c1139tr (by decide +kernel) c1139tl_closed c1139tr_closed
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 1416237217
noncomputable def c1140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3cc030c3cc0e3334c32333b3f1c3c43f1c0c4030f0c00f003c700d
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1140t⟩
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  decide +kernel
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 1544237217
noncomputable def c1141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300dc3c43f1cfc703100c3c3003c00f1
noncomputable def c1141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3cc030c3c00330c8c0e333b003
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1141t⟩
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tl.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tr.values = true := by
  decide +kernel
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 1736237217
noncomputable def c1142tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c703130c7c3103c30f000c3030f0c0031
noncomputable def c1142tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dffc400dc0373f133c7cf10fc4ff1
noncomputable def c1142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1142tll c1142tlr
noncomputable def c1142trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cccef338003f0c8c0e3337ccd30cbc0e
noncomputable def c1142trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3cc0ff00c00fc03fc0f
noncomputable def c1142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c1142trl c1142trr
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1142t⟩
theorem c1142tll_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tll.values = true := by
  decide +kernel
theorem c1142tlr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tlr.values = true := by
  decide +kernel
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1142tll c1142tlr (by decide +kernel) c1142tll_closed c1142tlr_closed
theorem c1142trl_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142trl.values = true := by
  decide +kernel
theorem c1142trr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142trr.values = true := by
  decide +kernel
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c1142trl c1142trr (by decide +kernel) c1142trl_closed c1142trr_closed
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 1800237217
noncomputable def c1143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc403100c3c3003c3031
noncomputable def c1143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f3338c030c3f00e3334c320038c0e
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1143t⟩
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tl.values = true := by
  decide +kernel
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tr.values = true := by
  decide +kernel
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 1864237217
noncomputable def c1144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300dc3c43f1cfc703100c3c3003c00f1
noncomputable def c1144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f00f0c3cc0330c8c0e333800f
noncomputable def c1144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1144tl c1144tr
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1144t⟩
theorem c1144tl_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tl.values = true := by
  decide +kernel
theorem c1144tr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tr.values = true := by
  decide +kernel
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1144tl c1144tr (by decide +kernel) c1144tl_closed c1144tr_closed
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 1992237217
noncomputable def c1145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3cc330c3cc0e3334c32333b3f1c3c43f1c0c4030f0c00f003c700d
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1145t⟩
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145t.values = true := by
  decide +kernel
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 2056237217
noncomputable def c1146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff1c0373f1c3c43f13fc7031f0c40f000c3c30c3c00f1
noncomputable def c1146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0ff0cc30fcc3cccef33bc32f334c323038c33
noncomputable def c1146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1146tl c1146tr
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1146t⟩
theorem c1146tl_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tl.values = true := by
  decide +kernel
theorem c1146tr_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tr.values = true := by
  decide +kernel
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1146tl c1146tr (by decide +kernel) c1146tl_closed c1146tr_closed
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 2120237217
noncomputable def c1147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc700d0fc73f13fc703103c40f000c3c30c3c30f1
noncomputable def c1147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0ff0cc30fcc3cccef33bc32f334c323038c33
noncomputable def c1147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1147tl c1147tr
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1147t⟩
theorem c1147tl_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tl.values = true := by
  decide +kernel
theorem c1147tr_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tr.values = true := by
  decide +kernel
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1147tl c1147tr (by decide +kernel) c1147tl_closed c1147tr_closed
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 2184237217
noncomputable def c1148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc700d0fc73f13fc703103c40f000c3c30c3c30f1
noncomputable def c1148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fc330c3f30f333bccef334c323038c33
noncomputable def c1148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1148tl c1148tr
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1148t⟩
theorem c1148tl_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tl.values = true := by
  decide +kernel
theorem c1148tr_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tr.values = true := by
  decide +kernel
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1148tl c1148tr (by decide +kernel) c1148tl_closed c1148tr_closed
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1149M : Machine 4 := unpackMachine4 2376237217
noncomputable def c1149tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2b0a000ec74baa8003b1dd758000143400065c92816758000143400065d971501580000a04ba800039d8aea0000e76355380001800000000060185380001802b20000e7600000003281
noncomputable def c1149tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5d0159775d5740565dd755d65d9755d57401cfb0405d65d975501580565dd755d65d9ab9015801cfb0755d0159ab9d5740002aa405d0159ab901759766ae405d0073ec1
noncomputable def c1149tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3000705760029) c1149tll c1149tlr
noncomputable def c1149trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xbaabb2ed66aeaaecbb598baaab2ed662eaa002b59abaa800ad66aeaaacbb598ace800364e2eba000d938002ab2ed26aeaa0000e08002800060e000aecbb49abae800364e
noncomputable def c1149trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xbaabb2ecebaeaaecbb3aebaaab2eceb000aacbb3acbaaab2eceb000aecbb3ac002ab2ecb3017401da15cbae800acb3015801da05cace800acb3aeba002b2cf55d0076857
noncomputable def c1149tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62055555) c1149trl c1149trr
noncomputable def c1149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 739405464450) c1149tl c1149tr
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x197640acbb2e565c00280018000), (unpackWindows 11 3 5 0x15d74bae959dd57402eabaa9755015856140028000), c1149t⟩
theorem c1149tll_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tll.values = true := by
  decide +kernel
theorem c1149tlr_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tlr.values = true := by
  decide +kernel
theorem c1149tl_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3000705760029) c1149tll c1149tlr (by decide +kernel) c1149tll_closed c1149tlr_closed
theorem c1149trl_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149trl.values = true := by
  decide +kernel
theorem c1149trr_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149trr.values = true := by
  decide +kernel
theorem c1149tr_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62055555) c1149trl c1149trr (by decide +kernel) c1149trl_closed c1149trr_closed
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 739405464450) c1149tl c1149tr (by decide +kernel) c1149tl_closed c1149tr_closed
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 2568237217
noncomputable def c1150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3cc32303830f03c70f100c3c30c0c4ccd
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1150t⟩
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  decide +kernel
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 3848237237
noncomputable def c1151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f133c7cf1303303100c3030f0c00f1
noncomputable def c1151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3cc0e30c80f2c3cbc0e
noncomputable def c1151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1151tl c1151tr
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1151t⟩
theorem c1151tl_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tl.values = true := by
  decide +kernel
theorem c1151tr_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tr.values = true := by
  decide +kernel
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1151tl c1151tr (by decide +kernel) c1151tl_closed c1151tr_closed
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 3848237257
noncomputable def c1152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f30f30c80f230380f1c3c4c0c00c3c30c0c4ccd
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1152t⟩
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  decide +kernel
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 3848237337
noncomputable def c1153tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f1303c7c0f1003c4c031f00c700f1c0030f03000030c030000c30030f00c0300c
noncomputable def c1153tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c30fc0c3cc30ffc03b300e3c038030fc03cb3032003c830cd3c3c7f0f1cc334300e
noncomputable def c1153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c1153tl c1153tr
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1153t⟩
theorem c1153tl_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153tl.values = true := by
  decide +kernel
theorem c1153tr_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153tr.values = true := by
  decide +kernel
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c1153tl c1153tr (by decide +kernel) c1153tl_closed c1153tr_closed
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 3848237377
noncomputable def c1154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330f303830f0038c3203cb00ec3c703103c4c0c00c3c3000c4ccd
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1154t⟩
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  decide +kernel
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 3848237437
noncomputable def c1155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f30f30c80f230380f1c3c4c3c00c3c30c0c4ccd
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1155t⟩
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  decide +kernel
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 3848237457
noncomputable def c1156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f1333703100c3c3030f3c31
noncomputable def c1156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3cc0ef0c80f2c3c830f
noncomputable def c1156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1156tl c1156tr
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1156t⟩
theorem c1156tl_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tl.values = true := by
  decide +kernel
theorem c1156tr_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tr.values = true := by
  decide +kernel
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1156tl c1156tr (by decide +kernel) c1156tl_closed c1156tr_closed
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 3848237477
noncomputable def c1157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f1333703100c3c3030f00f1
noncomputable def c1157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3cc0ef0c80f2c3c830f
noncomputable def c1157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1157tl c1157tr
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1157t⟩
theorem c1157tl_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157tl.values = true := by
  decide +kernel
theorem c1157tr_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157tr.values = true := by
  decide +kernel
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1157tl c1157tr (by decide +kernel) c1157tl_closed c1157tr_closed
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 3848237597
noncomputable def c1158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f30f033cc0e03c800e0c3cccd03c70f100c4030f0c0c3cc0c4c32
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1158t⟩
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158t.values = true := by
  decide +kernel
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 5256237217
noncomputable def c1159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330f030c30f000cc32303b00300340f1c3c403100c3c30c0c4ccd
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1159t⟩
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  decide +kernel
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 5320237217
noncomputable def c1160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fcc3cc0e30c800e030c0f1c3c403100c3c30c0c4ccd
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1160t⟩
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  decide +kernel
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 5512237217
noncomputable def c1161tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf13f3c40cf1303c7c0f10f3c7c330300c40330000c0f03030cc000f1
noncomputable def c1161tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc30ff0c3f00c3fcc3800c300c3f300e0cc3b30320c33730cd0c038f30e
noncomputable def c1161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c1161tl c1161tr
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1161t⟩
theorem c1161tl_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tl.values = true := by
  decide +kernel
theorem c1161tr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tr.values = true := by
  decide +kernel
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c1161tl c1161tr (by decide +kernel) c1161tl_closed c1161tr_closed
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 5896237217
noncomputable def c1162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8c0d3337ccd30c40f100c3c30c0c70f1
noncomputable def c1162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0fc3cc00f303803303cf00f
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1162t⟩
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tl.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tr.values = true := by
  decide +kernel
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 5960237217
noncomputable def c1163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcc3cc3230380f303c70f100c3c30c0c4ccd
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1163t⟩
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  decide +kernel
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 6216237217
noncomputable def c1164tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd4f400026a405d01599b92ea6000ec7400065d97152b0a000ec767a98003b1d67740001434000000328100019724a07533800018000000000601853800018001580000a075dd000050d
noncomputable def c1164tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x27a98000382000a000183b53d015977501580565dd405d01597752b0a0000e0b53d0075ec101759765d340560075ec1017597666e753d65d99b9017401d7b0753d65d974d
noncomputable def c1164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3658508245433) c1164tll c1164tlr
noncomputable def c1164trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x560076817000aacbb2ce7a9bb2ed669ea6acbb598ba9bb2ed660000ecb920cba9800ad669ea6002b598bae8003d56000aecbb498ace8003d569eba000f558ba9ab2ed66
noncomputable def c1164trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xba9bb2eceb9ea6ecbb3ae7a9ab2eceb000aacbb3acba9ab2eceb000aecbb3acace800aceb2eba002b3acba80003adbd4f401da13cac80003adb9ea0000eb6e7ae800aceb
noncomputable def c1164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24964982863) c1164trl c1164trr
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 716369190) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x197640acbb2e565c00280018000), (unpackWindows 11 3 5 0x13d74bae959dd4f402ea7a99753015856140028000), c1164t⟩
theorem c1164tll_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tll.values = true := by
  decide +kernel
theorem c1164tlr_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tlr.values = true := by
  decide +kernel
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3658508245433) c1164tll c1164tlr (by decide +kernel) c1164tll_closed c1164tlr_closed
theorem c1164trl_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164trl.values = true := by
  decide +kernel
theorem c1164trr_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164trr.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24964982863) c1164trl c1164trr (by decide +kernel) c1164trl_closed c1164trr_closed
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 716369190) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 7944237217
noncomputable def c1165tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1d2935907cc4000040c6dd2101d2835907cc4000059064e15005280000140400000000c50114a1400035874a7e10d34d35829f8400034d60a7e10034d35800075359064a00000000003002851c00000c0000050d64192800021640c6d40a7e14d34d358
noncomputable def c1165tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1d2934d641fc02144d640c6701d2834d641fc00085906543b00001064e200c014a00359017008503590319dd29f4d35a14274a7c00d68509d29f0d35a14214a1400001c09d29f0034d68574a7c34d35a15d29f4d34d6850001400002838001d59030a6e
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1493585525) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x5906534d60d35800d64d34c34d30034d35900d641640c0000c0000), (unpackWindows 8 3 6 0x74a7c001d01d28014a000205285000140000), c1165t⟩
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tl.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tr.values = true := by
  decide +kernel
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1493585525) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 8200237217
noncomputable def c1166tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a8a000e07405500002810000000ca0400041d3615000ecac2a80003c2b0aa0000000006014538000180000ee9b2a800028e0e9a8
noncomputable def c1166tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5500707170000e9b100c00032b040300010ac100c000560838200015856074aa2800038200013620e08002800050e
noncomputable def c1166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81352733) c1166tl c1166tr
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b0acd9583a70ac195800701c1ce9b00018000), (unpackWindows 4 3 5 0x15455140028000), c1166t⟩
theorem c1166tl_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166tl.values = true := by
  decide +kernel
theorem c1166tr_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166tr.values = true := by
  decide +kernel
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81352733) c1166tl c1166tr (by decide +kernel) c1166tl_closed c1166tr_closed
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 8264237217
noncomputable def c1167t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe9b100c05500707170000c42100c002800050e0000842100c0004d884032a8a000e07400000032810001074d8540028e0e9a800000000601453800018001540000a04aa28000382
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x41d300e03839d364d88621084200018000), (unpackWindows 4 3 5 0x15455140028000), c1167t⟩
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167t.values = true := by
  decide +kernel
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 8392237217
noncomputable def c1168tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12755854004bab18d801540000a040000003281001327562c0004c6318d8000000006014538000180000a393aaa0004d6318d8
noncomputable def c1168tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5500727170000eab120c0004636483000158d920caa28000382000118c6c940005631b250000eac6c94002800050e
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815543581) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x93aa01c9d58d6318c6239380018000), (unpackWindows 4 3 5 0x15455140028000), c1168t⟩
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168tl.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168tr.values = true := by
  decide +kernel
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815543581) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 8904237217
noncomputable def c1169t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe9b120c05500707170000c4a520c002800050e000094a520c0004d894832a8a000e07400000032810001074d8540028e0e9a800000000601453800018001540000a04aa28000382
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x41d300e03839d364d89625294a40018000), (unpackWindows 4 3 5 0x15455140028000), c1169t⟩
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169t.values = true := by
  decide +kernel
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 9096237217
noncomputable def c1170tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x17718c634005d8e318d044f638c634019d8e318d0017601c634113d80718d00000000060145380001802df6000e34019d80718d0
noncomputable def c1170tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16e01c69b4000468eca1000a3a3aea4004468e9b100011a38a04000468e615067718c634005500002810000000ca04aa28003a1d
noncomputable def c1170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1184813488336) c1170tll c1170tlr
noncomputable def c1170trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x22638d36e8002800050e016e01d36e80028e34dba022718c69b400cc631a6d022638c69b400c8e31a6d000b18c69b4aa28000382
noncomputable def c1170trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4634767000118d1c5c004463474f000a38d1d7c00051cc403000b18d36e8089c634dba003318d36e80550074717
noncomputable def c1170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3370339770) c1170trl c1170trr
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 685972077) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x46341c6801d23188e3100e31a380018000), (unpackWindows 8 3 5 0x3202dc08980aa001055140028000), c1170t⟩
theorem c1170tll_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tll.values = true := by
  decide +kernel
theorem c1170tlr_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tlr.values = true := by
  decide +kernel
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1184813488336) c1170tll c1170tlr (by decide +kernel) c1170tll_closed c1170tlr_closed
theorem c1170trl_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170trl.values = true := by
  decide +kernel
theorem c1170trr_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170trr.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3370339770) c1170trl c1170trr (by decide +kernel) c1170trl_closed c1170trr_closed
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 685972077) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 9352237217
noncomputable def c1171tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15547332840028e8eba900011a3985400000032810000c40ca04aa28003a1d2dfb1a6e341599ee34db82dfa000e3400003988180000000006014538000180566638d36e00550000281
noncomputable def c1171tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbb8d1d7c0555374767015401d1c5c05bd374eba0001473100c0028e3475f2ab31a3a6c8002800050e000ae62143805bd371a752ab31a6e93405b8071a752a8a0000e0805b8074eba
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787016617) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8d374dd371a0e3400e94dc4038c68ea398e6200018000), (unpackWindows 6 3 5 0xaac80b7015455140028000), c1171t⟩
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tl.values = true := by
  decide +kernel
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tr.values = true := by
  decide +kernel
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787016617) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 9416237217
noncomputable def c1172tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa393aaa4000464e6152a8a000e474000398828101540000a04000000328100011938a0405cba318c80173274632005c8e318c82d72000e3200000000180514e000060005bc64e8b0017201c632005cc6318c8
noncomputable def c1172tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa38c9d5c0003a32717000118c9c5c00049cc403000ae8cb2e8002c632cba015401c9c5c05a8072cba000a0001438002c9ccba2000b18c659405a8071965000a38c6594002ba319652a8a0000e080028e32cba
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 748493149) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4632746438c80394631746238c64e880718c9d27300018000), (unpackWindows 5 3 5 0xb5015455140028000), c1172t⟩
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tl.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tr.values = true := by
  decide +kernel
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 748493149) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 9480237217
noncomputable def c1173tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe65e4740005e5791d0000000ca04000464e6152a8a000e474003caf2ba02d72000e320003c9ccba0000000006014538000180000ecbcae800550000281
noncomputable def c1173tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x550072717000a38c9d5c00049cc4030000cbc900c0004af240300017920e08002800050e016a01c6594aa280003820000e620e0805a8072cba
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 686090921) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1795dccbcaf265e438c803900718c9d27300018000), (unpackWindows 5 3 5 0xb5015455140028000), c1173t⟩
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tl.values = true := by
  decide +kernel
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tr.values = true := by
  decide +kernel
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 686090921) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 9544237217
noncomputable def c1174tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5a807195d00011939854aa2800391d000a393aaa405500002810000000060145380001802d6e000e3200000003281
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa38c9d5c00049cc403015401c9c5c0003108403000a000143805a8072bba0000842100c0003988403
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815529858) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x719007200e3193a4e63988621084200018000), (unpackWindows 5 3 5 0xb5015455140028000), c1174t⟩
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tl.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815529858) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 9672237217
noncomputable def c1175tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a8a000e47400049d1b2501540000a04000000328100011939854004c9d18d80012e8c6360004c64e8b00000000060145380001802d72000e320004c6318d8
noncomputable def c1175tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x550072717000a38c9d5c00049cc4830000e8d920c00046364832a8a0000e08002800050e000118c6c940028e4eaa9016a01c659405a8072cba
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61020965) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xe3200e518c5d18c9d100e319380018000), (unpackWindows 5 3 5 0xb5015455140028000), c1175t⟩
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tl.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tr.values = true := by
  decide +kernel
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61020965) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 9736237217
noncomputable def c1176tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28e8eba900131a3a6c4aa28003a1d0000000ca04000468e61500011a3b09533d8e318d04cf718c6340b7d80038d00000000060145380001804cf601c63400550000281
noncomputable def c1176tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4c63474f000a38d1d7c00051d8483026718d36e800051cc483015401d1c5c002800050e016e01d36e8099c631a6d016e01c69b40998e31a6d2a8a0000e080998e34dba
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1281944033) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x46341c6801d23188e3100e31a380018000), (unpackWindows 7 3 5 0x2dc09980aa001255140028000), c1176t⟩
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176tl.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176tr.values = true := by
  decide +kernel
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1281944033) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 9800237217
noncomputable def c1177tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5ec6318d02dfa000e34005e80718d0017a38c6340099c634db8000000006014538000180026638d36e0099ee34db8
noncomputable def c1177tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28e8eba90001ba60a04000468e6152a8a000e8740000003281017b4dc634005ec69b8d001540000a04000468e281
noncomputable def c1177tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25482696912) c1177tll c1177tlr
noncomputable def c1177trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5b8074eba2a8a0000e08002800050e00131a3a6c8002ee31a75016e01c69d40028e31a75000b18c69d4002d371a75
noncomputable def c1177trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28e3475f000118d1c5c0006e3471700014dd309c00051cc483000b18d3ae8002ee34eba000b4dd3b880550074717
noncomputable def c1177tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 685985466) c1177trl c1177trr
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1281997389) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x234dd374dc6918d071a0074a6e3b8c63188e3100e31a380018000), (unpackWindows 6 3 5 0x5b80aa001255140028000), c1177t⟩
theorem c1177tll_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tll.values = true := by
  decide +kernel
theorem c1177tlr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tlr.values = true := by
  decide +kernel
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25482696912) c1177tll c1177tlr (by decide +kernel) c1177tll_closed c1177tlr_closed
theorem c1177trl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trl.values = true := by
  decide +kernel
theorem c1177trr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trr.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 685985466) c1177trl c1177trr (by decide +kernel) c1177trl_closed c1177trr_closed
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1281997389) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 9864237217
noncomputable def c1178tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1c69c140400004d640e150000000031404015f31a71368005280000140400004d6405010057dc4d34d60015f0d34d3580057d34d34d60565f0000d3580000000000c00a147000003000057c00d34d60015f69c4d358
noncomputable def c1178tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x14a1400001c08000500000a0e00015c4d359f400050d34d67d0001534d359f4000569c4d67d00024c69c6954956171331a5525585a70c695495610d331a5500014359064a4956100331a552558534cc695401590034d67d
noncomputable def c1178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90731184182813) c1178tll c1178tlr
noncomputable def c1178trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x955c4d6850d58550000cc4f0095434d6850c000069c69c2700025359054ec02554d35a1430000134d6405c0000590389030052800d6405c000571359f420001434d67d0800054d359f4200015a71a7dc8000071359017
noncomputable def c1178trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x955331a721c025570c69c870001434d6419c95617134d55b25585a713556c02550cc69c872558434d3556d585531a70c4f2558400d3556d58557134cc4f5615434d3313d58554d34cc4f56155a713313c95614d34d55b
noncomputable def c1178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 378597075635279) c1178trl c1178trr
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1481767231298) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 22 3 6 0x31a71a71a70c69331a0cc69c4d64d35834d600359a7137134d34d30d34c00d34d641a70c7133134cc0d33000cc0000c0000), (unpackWindows 8 3 6 0x25584015900954014a000245285000140000), c1178t⟩
theorem c1178tll_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tll.values = true := by
  decide +kernel
theorem c1178tlr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tlr.values = true := by
  decide +kernel
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90731184182813) c1178tll c1178tlr (by decide +kernel) c1178tll_closed c1178tlr_closed
theorem c1178trl_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178trl.values = true := by
  decide +kernel
theorem c1178trr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178trr.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 378597075635279) c1178trl c1178trr (by decide +kernel) c1178trl_closed c1178trr_closed
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1481767231298) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 10056237217
noncomputable def c1179tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc4f718c634313d8e318d02df638c634313d80718d00000000060145380001802df6000e340b7d80718d0
noncomputable def c1179tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb1a3af840028e8eba901711a3a6c4000468e61501540000a0400000032810000e624a04aa28003a1d
noncomputable def c1179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789676497104) c1179tll c1179tlr
noncomputable def c1179trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16e01d36e8002800050e000b473309805bc631a6d2e2638c69b405b8e31a6d2e2718c69b4aa28000382
noncomputable def c1179trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb18d1d7c05c463474f000a38d1d7c00051cc483016e38d36e8b89c634dba016f18d36e80550074717
noncomputable def c1179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 792839015866) c1179trl c1179trr
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24562309741) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x231a0e3400e918c471880718d1d47300018000), (unpackWindows 7 3 5 0x2e005b9713015455140028000), c1179t⟩
theorem c1179tll_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tll.values = true := by
  decide +kernel
theorem c1179tlr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tlr.values = true := by
  decide +kernel
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789676497104) c1179tll c1179tlr (by decide +kernel) c1179tll_closed c1179tlr_closed
theorem c1179trl_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179trl.values = true := by
  decide +kernel
theorem c1179trr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179trr.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 792839015866) c1179trl c1179trr (by decide +kernel) c1179trl_closed c1179trr_closed
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24562309741) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 10184237217
noncomputable def c1180tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5a807195d00011939854aa2800391d000a393aaa405500002810000000060145380001802d6e000e3200000003281
noncomputable def c1180tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa38c9d5c00049cc483015401c9c5c0003129483000a000143805a8072bba000094a520c0003989483
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815529858) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x719007200e3193a4e63989625294a40018000), (unpackWindows 5 3 5 0xb5015455140028000), c1180t⟩
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tl.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tr.values = true := by
  decide +kernel
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815529858) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 10376237217
noncomputable def c1181tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3340ccd033c4ccf10c334c031003c43330000c0f0303ccc0c0f1
noncomputable def c1181tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc30f0cc3b330e00c0f3c320c0380c32cf33730320f0cb300e
noncomputable def c1181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1181tl c1181tr
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1181t⟩
theorem c1181tl_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tl.values = true := by
  decide +kernel
theorem c1181tr_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tr.values = true := by
  decide +kernel
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1181tl c1181tr (by decide +kernel) c1181tl_closed c1181tr_closed
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 10504237217
noncomputable def c1182tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33343ccd0033430cdcc334f330300c4f030000c030300ccc000f1
noncomputable def c1182tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc30f0030c0cc30003f3c320c0380c32000cb30320f0c80303
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1182t⟩
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tl.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tr.values = true := by
  decide +kernel
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 10696237217
noncomputable def c1183tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c0ff303c3c0f330000c0f0300ccc03f30
noncomputable def c1183tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33730cd0333400f13ffc0c031030c430cd
noncomputable def c1183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c1183tll c1183tlr
noncomputable def c1183tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c3cc30f03c3c03030fcc8300e00c3f3c32030c83c32cff3433cdccf343fcdcc0c83332
noncomputable def c1183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c1183tl c1183tr
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1183t⟩
theorem c1183tll_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tll.values = true := by
  decide +kernel
theorem c1183tlr_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tlr.values = true := by
  decide +kernel
theorem c1183tl_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c1183tll c1183tlr (by decide +kernel) c1183tll_closed c1183tlr_closed
theorem c1183tr_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tr.values = true := by
  decide +kernel
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c1183tl c1183tr (by decide +kernel) c1183tl_closed c1183tr_closed
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 10760237217
noncomputable def c1184tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd003c430cdcc334f330000c0f0300ccc0c031
noncomputable def c1184tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30f0c038030300c3c3c32cf3373032030cb3c32
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1184t⟩
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184tl.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184tr.values = true := by
  decide +kernel
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 10824237217
noncomputable def c1185tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28dd37450000000ca04aa2800371d0001374dc74003ba6e9b0000000006014538000180016201ba6c00550000281
noncomputable def c1185tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3a6e6170001372100c0003a6e403015401b985c000210840300013730e08002800050e000a37322a80003908403
noncomputable def c1185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815529858) c1185tl c1185tr
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4dd31ba6e9b80374dc8721084200018000), (unpackWindows 4 3 5 0x15455140028000), c1185t⟩
theorem c1185tl_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tl.values = true := by
  decide +kernel
theorem c1185tr_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tr.values = true := by
  decide +kernel
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815529858) c1185tl c1185tr (by decide +kernel) c1185tl_closed c1185tr_closed
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 10952237217
noncomputable def c1186tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330cd0333400f10ffc0c0310c33430f00f3c03330000c0f0303ccc033f0
noncomputable def c1186tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc30f0c038033303ccc0c320f0c80fcdcf33403cdcc0cb3c32
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xcc3300), c1186t⟩
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 2) c1186tl.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 2) c1186tr.values = true := by
  decide +kernel
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 2) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 11336237217
noncomputable def c1187tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3340ccd033c4ccf10c334c031003c43330000c0f0303ccc0c0f1
noncomputable def c1187tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc30f0cc3b330e00ccf3c320c0380c32cf33730320f0cb300e
noncomputable def c1187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1187tl c1187tr
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1187t⟩
theorem c1187tl_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tl.values = true := by
  decide +kernel
theorem c1187tr_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tr.values = true := by
  decide +kernel
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1187tl c1187tr (by decide +kernel) c1187tl_closed c1187tr_closed
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 11464237217
noncomputable def c1188tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccdcf33430cdcc3340ccd3ccc0c031000c0f0300ccc000f1
noncomputable def c1188tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3c03f303fcc030f0c0380333030c83c32cf0c80cf3
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xcc3300), c1188t⟩
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tl.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tr.values = true := by
  decide +kernel
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 11592237217
noncomputable def c1189tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cd3f3c7fcf10f3c7c0f1033c73cf1003c7c330300c40330000c0f03030cc0c0f1
noncomputable def c1189tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c3fc30fff00f3c033f00c030f0300cf30efcc3b300ecc0c8300e0cc383c03
noncomputable def c1189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1189tl c1189tr
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1189t⟩
theorem c1189tl_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tl.values = true := by
  decide +kernel
theorem c1189tr_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tr.values = true := by
  decide +kernel
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1189tl c1189tr (by decide +kernel) c1189tl_closed c1189tr_closed
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 11976237217
noncomputable def c1190tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xaea465740028e5995d00012751854000518828100012720a04aa2800391d01540000a0405bd232cb8016f2ccb2e005bc9d48b0000000006014538000180016e01cb2e00000003281
noncomputable def c1190tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x12cc9c5c0028e4ea2b015401c9c5c000464e4030001993900c0005232717000b993ae880028e4eba2000b193ae88002800050e000b9966574aa28000382000aea32e880003a8c403
noncomputable def c1190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744855901) c1190tl c1190tr
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x332cc6591cb32752599523200e4ea47327464e1c9cea300018000), (unpackWindows 4 3 5 0x15455140028000), c1190t⟩
theorem c1190tl_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190tl.values = true := by
  decide +kernel
theorem c1190tr_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190tr.values = true := by
  decide +kernel
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744855901) c1190tl c1190tr (by decide +kernel) c1190tl_closed c1190tr_closed
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 12040237217
noncomputable def c1191tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x667718c632199d80718c8667638c6320003caf2ba0000000006014538000180000eebcae8199d80038c8
noncomputable def c1191tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19193b3440005e5791d0018393b344aa2800391d000f193af4005500002810000000ca0400049d791d
noncomputable def c1191tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 954526672) c1191tll c1191tlr
noncomputable def c1191trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x33201cb6e8002800050e000127518580005e48382033238c65b40ccc63196d2a8a0000e0800049d4382
noncomputable def c1191trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1918c9d9c000464ea33001838c9d9c0550072717033318cb6e80003af240300012bc900c0028e4ea2b
noncomputable def c1191tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 54909939130) c1191trl c1191trr
noncomputable def c1191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 54895516013) c1191tl c1191tr
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2f2bc9d795e4ebca3190e3200e518c471880718c9c39380018000), (unpackWindows 6 3 5 0xcc800c015455140028000), c1191t⟩
theorem c1191tll_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tll.values = true := by
  decide +kernel
theorem c1191tlr_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tlr.values = true := by
  decide +kernel
theorem c1191tl_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 954526672) c1191tll c1191tlr (by decide +kernel) c1191tll_closed c1191tlr_closed
theorem c1191trl_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191trl.values = true := by
  decide +kernel
theorem c1191trr_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191trr.values = true := by
  decide +kernel
theorem c1191tr_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 54909939130) c1191trl c1191trr (by decide +kernel) c1191trl_closed c1191trr_closed
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 54895516013) c1191tl c1191tr (by decide +kernel) c1191tl_closed c1191tr_closed
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 12360237217
noncomputable def c1192tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9cbe177c00272f7bdf0009cddef7c002730bbdf0009c806f7c00000000060145380001802cf2000df0009c8def7c0
noncomputable def c1192tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4ddef865016601be1940048def8650012f7be19400000032810272f7c2f4009cddf0bd001540000a04aa2800381d
noncomputable def c1192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42024766416) c1192tll c1192tlr
noncomputable def c1192trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4c2f0cd2001237c3348004bdf0cd2001377c33480598070cb20012f85e194aa28000382000a0001438004be14cb2
noncomputable def c1192trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28df0a4f000177c289c00042f0a27000a38326ac0003e146170000f85120c0005e14483015401c185c0003df0a27
noncomputable def c1192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69780611) c1192trl c1192trr
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1278146661) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1f0bbe1485e177c1ef80df000e10bbeef7bdef1bde01bc0018000), (unpackWindows 6 3 5 0x5980aa001255140028000), c1192t⟩
theorem c1192tll_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tll.values = true := by
  decide +kernel
theorem c1192tlr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tlr.values = true := by
  decide +kernel
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42024766416) c1192tll c1192tlr (by decide +kernel) c1192tll_closed c1192tlr_closed
theorem c1192trl_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192trl.values = true := by
  decide +kernel
theorem c1192trr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192trr.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69780611) c1192trl c1192trr (by decide +kernel) c1192trl_closed c1192trr_closed
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1278146661) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 14152237217
noncomputable def c1193tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3cf00fc33f003c30f000c3030f0c0cf0
noncomputable def c1193tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334ff1ffc700df3c43f103c70f133c73f1
noncomputable def c1193tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1193tll c1193tlr
noncomputable def c1193trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce3f38c0ef038cce3f37fcdf3343cdcf34c32
noncomputable def c1193trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3fcc0cf03300fc030c0ff03
noncomputable def c1193tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1193trl c1193trr
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1193t⟩
theorem c1193tll_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tll.values = true := by
  decide +kernel
theorem c1193tlr_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tlr.values = true := by
  decide +kernel
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1193tll c1193tlr (by decide +kernel) c1193tll_closed c1193tlr_closed
theorem c1193trl_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193trl.values = true := by
  decide +kernel
theorem c1193trr_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193trr.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1193trl c1193trr (by decide +kernel) c1193trl_closed c1193trr_closed
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 14216237217
noncomputable def c1194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccd0fc73f1c03703103c4cf000c3c303fc30f1
noncomputable def c1194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccfc303cc0cf033338fcecf34c323038c03
noncomputable def c1194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1194tl c1194tr
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1194t⟩
theorem c1194tl_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tl.values = true := by
  decide +kernel
theorem c1194tr_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tr.values = true := by
  decide +kernel
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1194tl c1194tr (by decide +kernel) c1194tl_closed c1194tr_closed
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 14536237217
noncomputable def c1195tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f8a46320007c6318c8001f48c6320aa780038c8000000006014538000180016f1c522c00078e318c8
noncomputable def c1195tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11c51854000518828100011c20a040550000281016e38c638005bc6318e0016f48c63800000003281
noncomputable def c1195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24562309344) c1195tll c1195tlr
noncomputable def c1195trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa0001438002e29195d2a8a0000e080028e3195d015401c70f40004631c3d000148c70f4002c63195d
noncomputable def c1195trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa38e28ac0004632797000148c9e5c0004638403000a38e2e88002c638ba200018a3100c0550072797
noncomputable def c1195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 774425506) c1195trl c1195trr
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815543581) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x118e071c4714c52348c63188e3100e38a300018000), (unpackWindows 4 3 5 0x15455140028000), c1195t⟩
theorem c1195tll_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tll.values = true := by
  decide +kernel
theorem c1195tlr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tlr.values = true := by
  decide +kernel
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24562309344) c1195tll c1195tlr (by decide +kernel) c1195tll_closed c1195tlr_closed
theorem c1195trl_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195trl.values = true := by
  decide +kernel
theorem c1195trr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195trr.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 774425506) c1195trl c1195trr (by decide +kernel) c1195trl_closed c1195trr_closed
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815543581) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 14856237217
noncomputable def c1196tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ffc3031f0c7cf000c3c3033c0ff0
noncomputable def c1196tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc334ccdf337ff133c7cf13fc700d
noncomputable def c1196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1196tll c1196tlr
noncomputable def c1196trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33f03bcceff3bc323f37fcd30c8c0e
noncomputable def c1196trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cfff330ccf3333ccc33f
noncomputable def c1196tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1196trl c1196trr
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1196t⟩
theorem c1196tll_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tll.values = true := by
  decide +kernel
theorem c1196tlr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tlr.values = true := by
  decide +kernel
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1196tll c1196tlr (by decide +kernel) c1196tll_closed c1196tlr_closed
theorem c1196trl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196trl.values = true := by
  decide +kernel
theorem c1196trr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196trr.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1196trl c1196trr (by decide +kernel) c1196trl_closed c1196trr_closed
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1197M : Machine 4 := unpackMachine4 15176237217
noncomputable def c1197tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca06ba880039d801580000a04ac880039d8000000006018538000180d54e0000600ba880039d8
noncomputable def c1197tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1740566ae6baa8003b1dd5740002aa4ac28003b1dd558000143400065d971500013e65c54baa8003b1d
noncomputable def c1197tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106730113) c1197tlll c1197tllr
noncomputable def c1197tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xaeaa0000e0b55d0073af12b0a0000e0805d4f9975501759765d5755d65d9755d5753e65d5405d0159755017401cf91755d0073e45d5753e66ae405d65d9ab9d5759766ae405d4f99ab9015801cf91755d0159755
noncomputable def c1197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3667098180281) c1197tll c1197tlr
noncomputable def c1197trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaeaaacbb59abaa800ad662eaaacbb59abaa800364e000aacbb498002bb2ed26000bccbb498baa800ad66
noncomputable def c1197trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15801da25c0003b2e4830001ccb920cbaa8e7cd66aeaaecbb598baaf32ed66aeabccbb59abaa8e7cd66
noncomputable def c1197trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 801744547174) c1197trll c1197trlr
noncomputable def c1197trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xaeaa39f33ac0028e7cceb2eaa39f33acbaaf32ecebaeaaecbb3ac002f32ecebaeabccbb3ac002bb2eceb2eaaacbb3aebaaab2ecebd57401da35ebaa800acb3000a39f32cc05d00768d7000aacbb3acbaabb2eceb
noncomputable def c1197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 801682533555) c1197trl c1197trr
noncomputable def c1197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090190) c1197tl c1197tr
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x39f27cce5d902b201cf9973b2e565c00280018000), (unpackWindows 8 3 5 0xd57402eabaa9755015856140028000), c1197t⟩
theorem c1197tlll_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tlll.values = true := by
  decide +kernel
theorem c1197tllr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tllr.values = true := by
  decide +kernel
theorem c1197tll_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106730113) c1197tlll c1197tllr (by decide +kernel) c1197tlll_closed c1197tllr_closed
theorem c1197tlr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tlr.values = true := by
  decide +kernel
theorem c1197tl_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3667098180281) c1197tll c1197tlr (by decide +kernel) c1197tll_closed c1197tlr_closed
theorem c1197trll_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197trll.values = true := by
  decide +kernel
theorem c1197trlr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197trlr.values = true := by
  decide +kernel
theorem c1197trl_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 801744547174) c1197trll c1197trlr (by decide +kernel) c1197trll_closed c1197trlr_closed
theorem c1197trr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197trr.values = true := by
  decide +kernel
theorem c1197tr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 801682533555) c1197trl c1197trr (by decide +kernel) c1197trl_closed c1197trr_closed
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090190) c1197tl c1197tr (by decide +kernel) c1197tl_closed c1197tr_closed
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 15368237217
noncomputable def c1198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffc0e30c8c0e0cfcccd33c7cf103c4030f0c3031c3c7ccd
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1198t⟩
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  decide +kernel
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 16648237237
noncomputable def c1199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f133c7cf1f03303100c3030f0c00f1
noncomputable def c1199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc0e30c8cf2f3cbc0e
noncomputable def c1199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1199tl c1199tr
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1199t⟩
theorem c1199tl_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tl.values = true := by
  decide +kernel
theorem c1199tr_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tr.values = true := by
  decide +kernel
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1199tl c1199tr (by decide +kernel) c1199tl_closed c1199tr_closed
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 16648237257
noncomputable def c1200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cfcc0e33cbcf20cffccdc3c4ccdc0c4030f0c3c0c03c4c32
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1200t⟩
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  decide +kernel
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 16648237357
noncomputable def c1201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fc0fc33f3038c3233c803f30340f1c3c7c0c00c3c30c0c4ccd
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1201t⟩
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  decide +kernel
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 16648237377
noncomputable def c1202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33f30c8cf230380f1c3c7c0c00c3c30c0c4ccd
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1202t⟩
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  decide +kernel
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 16648237397
noncomputable def c1203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4ccdf33703100c3c30f0300f1
noncomputable def c1203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc3f33cbcf2303bc3f
noncomputable def c1203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1203tl c1203tr
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1203t⟩
theorem c1203tl_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tl.values = true := by
  decide +kernel
theorem c1203tr_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tr.values = true := by
  decide +kernel
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1203tl c1203tr (by decide +kernel) c1203tl_closed c1203tr_closed
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 16648237437
noncomputable def c1204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cfcc0e33cbcf20cffccdc3c4ccdc0c4030f0c3c3c03c4c32
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1204t⟩
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  decide +kernel
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 16648237457
noncomputable def c1205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f1333703100c3c30f0f3c31
noncomputable def c1205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cfcc0ef0c8cf2f3c833f
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1205t⟩
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tl.values = true := by
  decide +kernel
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tr.values = true := by
  decide +kernel
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 16648237477
noncomputable def c1206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f1333703100c3c30f0f00f1
noncomputable def c1206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cfcc0ef0c8cf2f3c833f
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1206t⟩
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tl.values = true := by
  decide +kernel
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tr.values = true := by
  decide +kernel
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 16648237557
noncomputable def c1207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33f30c8cf230380f1c3c7c3c00c3c30c0c4ccd
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1207t⟩
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  decide +kernel
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 16648237597
noncomputable def c1208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4ccdf33703100c3c30f0f00f1
noncomputable def c1208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3cfff3f33fc33ff3c8c0ef03b33f
noncomputable def c1208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1208tl c1208tr
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1208t⟩
theorem c1208tl_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tl.values = true := by
  decide +kernel
theorem c1208tr_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tr.values = true := by
  decide +kernel
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1208tl c1208tr (by decide +kernel) c1208tl_closed c1208tr_closed
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 18056237217
noncomputable def c1209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfcc0330c8c0e330f0f1c03703100c3c3003c4ccd
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1209t⟩
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  decide +kernel
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 18120237217
noncomputable def c1210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfcc0e30cb00e330c0f1c3c403100c3c30c0c4ccd
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1210t⟩
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210t.values = true := by
  decide +kernel
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 18376237217
noncomputable def c1211tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa39469940004a32d3d000168cb4f4aa28003a1d00012d20a040004b56615015401cb4f40000003281017368ca3a00550000281017201ca3a00000000180514e000060005ccb568b0017328ca3a00005988281
noncomputable def c1211tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1fab4654c0078e51953001f194654c0028e5ab2b000128d1e5c0005a347972a9e000e54c000465a403000b196b2880006acc403000bab33288002ead1a652a8a0000e08002800050e000a396b2880550074797
noncomputable def c1211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744823397) c1211tl c1211tr
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8cb4396a5ab5a32946401cb568c6511ca3ab300018000), (unpackWindows 4 3 5 0x15455140028000), c1211t⟩
theorem c1211tl_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211tl.values = true := by
  decide +kernel
theorem c1211tr_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211tr.values = true := by
  decide +kernel
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744823397) c1211tl c1211tr (by decide +kernel) c1211tl_closed c1211tr_closed
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 18440237217
noncomputable def c1212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccff30e303830e330f0f1333703100c3c3003c4c32
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1212t⟩
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  decide +kernel
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 18696237217
noncomputable def c1213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbc0d3337ccdf0c40f100c3c30c0c70f1
noncomputable def c1213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3ff3ccc3f303bc3333cfc3f
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1213t⟩
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tl.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tr.values = true := by
  decide +kernel
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 18760237217
noncomputable def c1214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffcf3f038cf30cfcc323337ccd03c4030f0c3031c3c4c0e
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1214t⟩
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  decide +kernel
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 19016237217
noncomputable def c1215tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19765c5400065c9281d4f400014340560000281000000006018538000180d4ce00006000000003281
noncomputable def c1215tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd4f597666e753d01599b9017597666e753d00009a92b0a000ec74ba98003b1d9ea6000ec7405d01599b9
noncomputable def c1215tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91854613) c1215tlll c1215tllr
noncomputable def c1215tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xaecbb498002800060e000aacbb498ac28000382d4f55e65d3753d00759f19ea60000e0b53d65d974dd4f40565d3405d65d974dd4f401d791753d57999b9015801d791405d0075e4501740565d3405d579974d
noncomputable def c1215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25056352697) c1215tll c1215tlr
noncomputable def c1215trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ea7ccbb598ba9bb2ed669ea6ecbb598ba9ab2ed669ea6000f558ba9800ad669ea6002b59a7a9ab2ed66
noncomputable def c1215trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd4f401da33c0028ebccb3017401da33c000732e4832ea63af359a7a98ebcd660000ecb920c0560076897
noncomputable def c1215trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2725680180582) c1215trll c1215trlr
noncomputable def c1215trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9ea63af33ac0028ebcceb2ea63af33acba9f32eceb9ea6ecbb3ac002f32eceb9ea7ccbb3ac002bb2eceb2ea6acbb3ae7a9ab2eceb9ea6002b3acba88003adb9ea2000eb6cba9800aceb000aacbb3acba9bb2eceb
noncomputable def c1215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741016091355) c1215trl c1215trr
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 791866662) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x3af2bcce5d902b201d79973b2e565c00280018000), (unpackWindows 8 3 5 0xd4f402ea7a99753015856140028000), c1215t⟩
theorem c1215tlll_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tlll.values = true := by
  decide +kernel
theorem c1215tllr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tllr.values = true := by
  decide +kernel
theorem c1215tll_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91854613) c1215tlll c1215tllr (by decide +kernel) c1215tlll_closed c1215tllr_closed
theorem c1215tlr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tlr.values = true := by
  decide +kernel
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25056352697) c1215tll c1215tlr (by decide +kernel) c1215tll_closed c1215tlr_closed
theorem c1215trll_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trll.values = true := by
  decide +kernel
theorem c1215trlr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trlr.values = true := by
  decide +kernel
theorem c1215trl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2725680180582) c1215trll c1215trlr (by decide +kernel) c1215trll_closed c1215trlr_closed
theorem c1215trr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trr.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741016091355) c1215trl c1215trr (by decide +kernel) c1215trl_closed c1215trr_closed
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 791866662) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 20552237217
noncomputable def c1216tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x56000028165580000a040045a399b8ef7568e66e3bdd00769f8ef743b466a00028ed1cb000000000601853800018007743b466a3aca8ed1cb0
noncomputable def c1216tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xeda33ee9077b68cfba7bd60003ad907583b45597bd60ed156500011ccfa87bd60076f45000168e5c54ac28003b1dab0a000ec77bd65a39755
noncomputable def c1216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1216tll c1216tlr
noncomputable def c1216trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3bde8ed164eef7a01d9938002800060eeb2a00018381de8ed164eef7b1ccfba4ac28000382077a3b4fba7bde8ed3ee9077b1ccfba6ac28000382
noncomputable def c1216trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1de8eded33ef7a3b7b4cfbdeda2ad33077b1cbb4cfbdec72ed33655801da25c00eda2ad33ef7b68e5938000472e403015801da25c1deda2ad33
noncomputable def c1216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3986921038) c1216trl c1216trr
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4114270600937) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x5a3900ec3b440018000), (unpackWindows 11 3 5 0x1def41de801deb2bdeb195600acab0a56140028000), c1216t⟩
theorem c1216tll_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tll.values = true := by
  decide +kernel
theorem c1216tlr_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tlr.values = true := by
  decide +kernel
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1216tll c1216tlr (by decide +kernel) c1216tll_closed c1216tlr_closed
theorem c1216trl_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216trl.values = true := by
  decide +kernel
theorem c1216trr_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216trr.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3986921038) c1216trl c1216trr (by decide +kernel) c1216trl_closed c1216trr_closed
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4114270600937) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 20744237217
noncomputable def c1217tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x14457385452850000d41d75d6035216d20014a000005010000000031404000851135b4801d6035216d2000050d4457280000000000c00a1470000030075848000d6d2187580d485b48
noncomputable def c1217tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x75d2800d47a1452850000070201d75485b7585875d5216dd6175d75485b7585d75800d6dd4900075485b7584075800d6dd4961d28000078d4074a0d445e3561d60035b7525d61d5216dd61
noncomputable def c1217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1154932001) c1217tll c1217tlr
noncomputable def c1217trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x612480000343c014a00351117612200000200dd612000008030000115ce200dd75d0d484a6e208200000200c075d0d484a6e75874000d29b8001d51134a6e61d74352129b9220800000803
noncomputable def c1217trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x7580d44527b75d6000d449edd6120000d253008483511357d87580000127b75d74351e60ac00085115d23b00075445e60ac075d0d47982b61d74351e60add61200352147
noncomputable def c1217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 516895019604011) c1217trl c1217trr
noncomputable def c1217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21474839054) c1217tl c1217tr
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0xd485445700350351151134000d0000c0000), (unpackWindows 17 3 6 0x1d75d61d74075d75874001d75d61875801d61d612005298488488208208000205285000140000), c1217t⟩
theorem c1217tll_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217tll.values = true := by
  decide +kernel
theorem c1217tlr_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217tlr.values = true := by
  decide +kernel
theorem c1217tl_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1154932001) c1217tll c1217tlr (by decide +kernel) c1217tll_closed c1217tlr_closed
theorem c1217trl_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217trl.values = true := by
  decide +kernel
theorem c1217trr_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217trr.values = true := by
  decide +kernel
theorem c1217tr_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 516895019604011) c1217trl c1217trr (by decide +kernel) c1217trl_closed c1217trr_closed
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21474839054) c1217tl c1217tr (by decide +kernel) c1217tl_closed c1217tr_closed
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 20936237217
noncomputable def c1218tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15558cb4f4aa2800391d015401cb4f400049f561500015620a04000598828100012d59854000000328101732d5a2c00550000281000a393eaa00000000180514e0000600000464f180017327d62c000049e3281
noncomputable def c1218tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2c65ab2b000168c9e5c0028e5ab2b015401c9e5c0003eac4030001ab3100c0005632797000afab32880028e4f50e000b193d438aa28000382000afac6594002ead1965000a0001438002eaccca2
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22911593789) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1196872d4b5693eb68cab190072d5a2fac63278e4fd598fab00018000), (unpackWindows 4 3 5 0x15455140028000), c1218t⟩
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tl.values = true := by
  decide +kernel
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tr.values = true := by
  decide +kernel
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22911593789) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 21000237217
noncomputable def c1219tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a8a000e07405500002810000000ca0400041f3615000ecac2a80003c2b0aa0000000006014538000180000ef9b2a800028e0f9a8
noncomputable def c1219tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5500707970000f9b100c00032b040300010ac100c000560838200015856074aa2800038200013620e08002800050e
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81352733) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b0acd9583e70ac195800701c1ef9b00018000), (unpackWindows 4 3 5 0x15455140028000), c1219t⟩
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219tl.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219tr.values = true := by
  decide +kernel
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81352733) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 21064237217
noncomputable def c1220t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf9b100c05500707970000c42100c002800050e0000842100c0004d884032a8a000e0740000003281000107cd8540028e0f9a800000000601453800018001540000a04aa28000382
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x41f300e0383df364d88621084200018000), (unpackWindows 4 3 5 0x15455140028000), c1220t⟩
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 2) c1220t.values = true := by
  decide +kernel
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 21192237217
noncomputable def c1221tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc33cf00cfc0f3f03fcc00cf0000c0f0303ccc03cf0
noncomputable def c1221tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccd33c3430cdcc334c00d300c400f100fc4c30d
noncomputable def c1221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1221tll c1221tlr
noncomputable def c1221trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc300e0c3383cce0ff373fcd00f34c3cd03f373032
noncomputable def c1221trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f00cfcc33f03cfc3f330f0cf3c3303ccf3f33
noncomputable def c1221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c1221trl c1221trr
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1221t⟩
theorem c1221tll_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tll.values = true := by
  decide +kernel
theorem c1221tlr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tlr.values = true := by
  decide +kernel
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1221tll c1221tlr (by decide +kernel) c1221tll_closed c1221tlr_closed
theorem c1221trl_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221trl.values = true := by
  decide +kernel
theorem c1221trr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221trr.values = true := by
  decide +kernel
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c1221trl c1221trr (by decide +kernel) c1221trl_closed c1221trr_closed
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 21704237217
noncomputable def c1222t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf9b120c05500707970000c4a520c002800050e000094a520c0004d894832a8a000e0740000003281000107cd8540028e0f9a800000000601453800018001540000a04aa28000382
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x41f300e0383df364d89625294a40018000), (unpackWindows 4 3 5 0x15455140028000), c1222t⟩
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222t.values = true := by
  decide +kernel
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 21768237217
noncomputable def c1223tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf1ff3c40cf10f3c73cf1003c4c0f1000c0f030300c7c0f1
noncomputable def c1223tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cfff30e00cfcc33fcc038330ecc33730320c038f30e
noncomputable def c1223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1223tl c1223tr
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1223t⟩
theorem c1223tl_closed : every (GhostNGram.checkLocal c1223M c1223S 2) c1223tl.values = true := by
  decide +kernel
theorem c1223tr_closed : every (GhostNGram.checkLocal c1223M c1223S 2) c1223tr.values = true := by
  decide +kernel
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 2) c1223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1223tl c1223tr (by decide +kernel) c1223tl_closed c1223tr_closed
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 23048237257
noncomputable def c1224tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cdcc33400f1303c7c0f13cc33f30c000c0f0300cc30c031
noncomputable def c1224tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cff300e00cfcc33f3f3cbfcf2033c83cf2cf3c8300e
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1224t⟩
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224tl.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224tr.values = true := by
  decide +kernel
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 23048237337
noncomputable def c1225tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810001480ca050d7d9765e8000abb6a9910d780765e801500000a0405c8076d4c017365db5300006a9018000000000601053800018000016d520500028edaa64
noncomputable def c1225tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15001da65c05459769b7000abb4f288a868eda7d22a1abb69f48002800040e000baa410380545b546c12a1a3b2ecf4a86aecbb3d2a0a0000e080028ed3ca2
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722225609501) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x176d0edab2ec01dadaa6a905d963b2c0018000), (unpackWindows 5 3 5 0x150d015054140028000), c1225t⟩
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tl.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tr.values = true := by
  decide +kernel
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722225609501) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 23048237377
noncomputable def c1226tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc337303230cc400f10c334f30c300c4f00c000c0f0300cc300331
noncomputable def c1226tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30cfc0c0e0f03b3c0ecf3c8300ecc3c80cf20f3cb300e
noncomputable def c1226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1226tl c1226tr
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1226t⟩
theorem c1226tl_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226tl.values = true := by
  decide +kernel
theorem c1226tr_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226tr.values = true := by
  decide +kernel
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1226tl c1226tr (by decide +kernel) c1226tl_closed c1226tr_closed
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 23048237457
noncomputable def c1227tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f10c337c031003c4f0f13ccf3f33c000c0f0300ccf0c031
noncomputable def c1227tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33ff0cfc300efc038033fcf3c8fcf2cc0c80cf20f3cbfcf2
noncomputable def c1227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1227tl c1227tr
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1227t⟩
theorem c1227tl_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227tl.values = true := by
  decide +kernel
theorem c1227tr_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227tr.values = true := by
  decide +kernel
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1227tl c1227tr (by decide +kernel) c1227tl_closed c1227tr_closed
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 24520237217
noncomputable def c1228tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3b30cdcc0c8300e003c700f1000c0f030300c430cd
noncomputable def c1228tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33fcf30c033fc0cfcccc330c380cc3c330c3cc3
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197390) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c1228t⟩
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228tl.values = true := by
  decide +kernel
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228tr.values = true := by
  decide +kernel
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197390) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 24840237217
noncomputable def c1229tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b650e0dac92a0a0000e09e82800381d556c000df040050e0dac9b3d00000a04000000328100000000601053800018001500000a04a82800381d
noncomputable def c1229tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xad9e383648c0540070697b3d001c1a5c0028e0d92302aa01c2cdacaa8070b36000a000103ab67800040e000106c945955b41b253e
noncomputable def c1229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2096615129986) c1229tl c1229tr
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe038340018000), (unpackWindows 12 3 5 0x556d65540aad6cfad94002acf400a87a0a54140028000), c1229t⟩
theorem c1229tl_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tl.values = true := by
  decide +kernel
theorem c1229tr_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tr.values = true := by
  decide +kernel
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2096615129986) c1229tl c1229tr (by decide +kernel) c1229tl_closed c1229tr_closed
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 25096237217
noncomputable def c1230tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4d294a4d2a8a0000e08004ba93a35001349d2934004ce94a4d0000000ca04aa2800371d00000000601453800018001540000a04058806ea35
noncomputable def c1230tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa375271c0004e949a700014a5269c0028dcd8ab015401b9a5c0003a93697000149b520c0004e9348300014a4d20c00052749a7
noncomputable def c1230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1230tl c1230tr
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xa5293a5293a0dd4752601b80018000), (unpackWindows 4 3 5 0x15455140028000), c1230t⟩
theorem c1230tl_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230tl.values = true := by
  decide +kernel
theorem c1230tr_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230tr.values = true := by
  decide +kernel
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1230tl c1230tr (by decide +kernel) c1230tl_closed c1230tr_closed
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 25160237217
noncomputable def c1231tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300ecc03830cdcc3373032003c4c0f1000c0f030300c7c0f1
noncomputable def c1231tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cfffcf300cfcc33f0f3cf3cf33cc3bf30e033ccfcf3
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1231t⟩
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tl.values = true := by
  decide +kernel
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tr.values = true := by
  decide +kernel
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 12680277217
noncomputable def c1232tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800050e00014865c580e90194df594a400037d5d29000cdf52a8a0000e08aa28003b9d94a4000369405500002810000000060145380001800000000ca040073290de5
noncomputable def c1232tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d2d800ced32a8a003297e52d8000eb30154065205c002b290cab03b60653b0c007329d96e94b6000120e529001d96e94a400265b9d29001d96e03a406765b945b800060f
noncomputable def c1232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2003870718318) c1232tl c1232tr
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x328ca400060000), (unpackWindows 8 3 5 0x94a4e9480e9000e015455140028000), c1232t⟩
theorem c1232tl_closed : every (GhostNGram.checkLocal c1232M c1232S 2) c1232tl.values = true := by
  decide +kernel
theorem c1232tr_closed : every (GhostNGram.checkLocal c1232M c1232S 2) c1232tr.values = true := by
  decide +kernel
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 2) c1232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2003870718318) c1232tl c1232tr (by decide +kernel) c1232tl_closed c1232tr_closed
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 20488277337
noncomputable def c1233tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x52d649d200052002d6485083e000b5921480f8002d64850000048b583000000000000c008147000003008051c00000c00000058b58300
noncomputable def c1233tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x203e000b5923c80f4522d678b203d158b59e2c20f8002d648f203d179849e2c0001562d6748203d100001e2c80f44b59278b203d100b59e2c
noncomputable def c1233tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22694698272) c1233tllll c1233tlllr
noncomputable def c1233tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x203e059e6123c20f81279848f203e049e6123c20f81679848f083e001e6123c80f8122d648f083e058b5923c80f8162d648f203e001e6123c
noncomputable def c1233tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x83e06122d65420f81648b595203e05922d65400521848b595000005922d6543e03d649e6110f80f612798443e03cb59e611001485922d654
noncomputable def c1233tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 272743308695620) c1233tllrl c1233tllrr
noncomputable def c1233tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 144999315771964) c1233tlll c1233tllr
noncomputable def c1233tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xf80f6122d66c3e014000b59b0f80f0002d66c3e03d648b59b203e02d62d65400000b58b595001482d62d65420f80b58b595052050002d66c
noncomputable def c1233tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x520f79849d8080f4562d635e0520f2d649d803e03cb592760203d100b58d7880f44000035e203d12d648d7880f45e61235e203d148b58d78
noncomputable def c1233tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 272744069650028) c1233tlrll c1233tlrlr
noncomputable def c1233tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x2d60c50120f800000140603e0000005010000000031404f80f58b59d801483d22d67600f80f48b59d801483d62d67600014800000501
noncomputable def c1233tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x203e06127553d80f81649d54f401486127553d20f81849d54f401485927553d00000b59d545452050000db1d3e01400036c7483e05927553d
noncomputable def c1233tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1495749909) c1233tlrrl c1233tlrrr
noncomputable def c1233tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 272745346932096) c1233tlrl c1233tlrr
noncomputable def c1233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 567212190651988) c1233tll c1233tlr
noncomputable def c1233trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x83e048b58f493e03cb58d6d1483e000b58f4980f8002d63d24f80f59235b4520f80b59d54f603e02d67553d3e03c000d6d14f80f61235b45
noncomputable def c1233trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1480002cf5980f8127983d2483e059e60f4980f8167983d2603e001e60f4920f8162d63d2603e058b58f4920f8007983d2483e049e60f49
noncomputable def c1233trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 567211780837193) c1233trlll c1233trllr
noncomputable def c1233trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x83e02d62cf5920f81848b3d6603e06122cf5900520b58b3d6603e05922cf5980f80000b3d6401485922cf5920f81648b3d6401486122cf59
noncomputable def c1233trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x520f2d64a02e0001562d62038520f0000202e3e03c000080b8000500b5880e1481400001c08f805000007020001400002038000548b5880e
noncomputable def c1233trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 567211322429273) c1233trlrl c1233trlrr
noncomputable def c1233trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 144998096097113) c1233trll c1233trlr
noncomputable def c1233trrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xf80f0002d15a3e03d22d680b8520f58b5a02e3e03d62d680b8f80f00b5a02e1483de61280b8f80f7984a02e1483c02d680b8520f48b5a02e
noncomputable def c1233trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x203db00000b373e03cb59e4588815b00000b0f8056c00002c3cf80f592791623e03d848b4568f80f2d62d15a3e03c001e4588f80f61279162
noncomputable def c1233trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 272744803651930) c1233trrll c1233trrlr
noncomputable def c1233trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xf81579848b7714854b5922ddcf8152d648b7714855e6122dde03db58b58b3780f6de6122cde03db00b58b3780f6d22d62cdc00152d648b77
noncomputable def c1233trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x3e05562d62ddc001558b58b771485562d62ddc521548b58b771485402d62ddcf81500b58b770005522d62ddcf81548b58b77
noncomputable def c1233trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90206210935) c1233trrrl c1233trrrr
noncomputable def c1233trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 567189847706423) c1233trrl c1233trrr
noncomputable def c1233tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 272744069767214) c1233trl c1233trr
noncomputable def c1233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1409511019837) c1233tl c1233tr
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 6 0xb59e61279649e00079679849e60079858b5922d600b59e6122d648b58b6122d648b0002c0000), (unpackWindows 9 3 6 0x203e020f80f80f1483c01483e0145205000140000), c1233t⟩
theorem c1233tllll_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tllll.values = true := by
  decide +kernel
theorem c1233tlllr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tlllr.values = true := by
  decide +kernel
theorem c1233tlll_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22694698272) c1233tllll c1233tlllr (by decide +kernel) c1233tllll_closed c1233tlllr_closed
theorem c1233tllrl_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tllrl.values = true := by
  decide +kernel
theorem c1233tllrr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tllrr.values = true := by
  decide +kernel
theorem c1233tllr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 272743308695620) c1233tllrl c1233tllrr (by decide +kernel) c1233tllrl_closed c1233tllrr_closed
theorem c1233tll_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 144999315771964) c1233tlll c1233tllr (by decide +kernel) c1233tlll_closed c1233tllr_closed
theorem c1233tlrll_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tlrll.values = true := by
  decide +kernel
theorem c1233tlrlr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tlrlr.values = true := by
  decide +kernel
theorem c1233tlrl_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 272744069650028) c1233tlrll c1233tlrlr (by decide +kernel) c1233tlrll_closed c1233tlrlr_closed
theorem c1233tlrrl_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tlrrl.values = true := by
  decide +kernel
theorem c1233tlrrr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tlrrr.values = true := by
  decide +kernel
theorem c1233tlrr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1495749909) c1233tlrrl c1233tlrrr (by decide +kernel) c1233tlrrl_closed c1233tlrrr_closed
theorem c1233tlr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 272745346932096) c1233tlrl c1233tlrr (by decide +kernel) c1233tlrl_closed c1233tlrr_closed
theorem c1233tl_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 567212190651988) c1233tll c1233tlr (by decide +kernel) c1233tll_closed c1233tlr_closed
theorem c1233trlll_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trlll.values = true := by
  decide +kernel
theorem c1233trllr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trllr.values = true := by
  decide +kernel
theorem c1233trll_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 567211780837193) c1233trlll c1233trllr (by decide +kernel) c1233trlll_closed c1233trllr_closed
theorem c1233trlrl_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trlrl.values = true := by
  decide +kernel
theorem c1233trlrr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trlrr.values = true := by
  decide +kernel
theorem c1233trlr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 567211322429273) c1233trlrl c1233trlrr (by decide +kernel) c1233trlrl_closed c1233trlrr_closed
theorem c1233trl_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 144998096097113) c1233trll c1233trlr (by decide +kernel) c1233trll_closed c1233trlr_closed
theorem c1233trrll_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trrll.values = true := by
  decide +kernel
theorem c1233trrlr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trrlr.values = true := by
  decide +kernel
theorem c1233trrl_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 272744803651930) c1233trrll c1233trrlr (by decide +kernel) c1233trrll_closed c1233trrlr_closed
theorem c1233trrrl_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trrrl.values = true := by
  decide +kernel
theorem c1233trrrr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trrrr.values = true := by
  decide +kernel
theorem c1233trrr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90206210935) c1233trrrl c1233trrrr (by decide +kernel) c1233trrrl_closed c1233trrrr_closed
theorem c1233trr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 567189847706423) c1233trrl c1233trrr (by decide +kernel) c1233trrl_closed c1233trrr_closed
theorem c1233tr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 272744069767214) c1233trl c1233trr (by decide +kernel) c1233trl_closed c1233trr_closed
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1409511019837) c1233tl c1233tr (by decide +kernel) c1233tl_closed c1233tr_closed
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 20488277377
noncomputable def c1234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc3bc3f30c8c0e0c380f1c3c4ccc00c3c30c0c4cfd
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1234t⟩
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  decide +kernel
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 20488277537
noncomputable def c1235tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f03ff0cffc333f0000c0f0300cfc00ff0
noncomputable def c1235tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc4c031003c40ffccc3f003fc30ff0cffc
noncomputable def c1235tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c1235tll c1235tlr
noncomputable def c1235tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcffff33ff0ffff30ffcc0fcf03f0cffc33cecc0c8300e03ff430fdcc3f4c3fd33ff43fce
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1235t⟩
theorem c1235tll_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235tll.values = true := by
  decide +kernel
theorem c1235tlr_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235tlr.values = true := by
  decide +kernel
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c1235tll c1235tlr (by decide +kernel) c1235tll_closed c1235tlr_closed
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235tr.values = true := by
  decide +kernel
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 20488277577
noncomputable def c1236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f703103c70f1c3f0cfc00c3c3003f3cfc
noncomputable def c1236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ff3ce3f38c3f3fc8c0e30c83f2cfc83ce
noncomputable def c1236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1236tl c1236tr
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1236t⟩
theorem c1236tl_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tl.values = true := by
  decide +kernel
theorem c1236tr_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tr.values = true := by
  decide +kernel
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1236tl c1236tr (by decide +kernel) c1236tl_closed c1236tr_closed
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 24456277217
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd30cb0fd33f43fd03c70f100c3c30c0c40fd
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ff3fff0ff33fc3ff30ffc3f0f0f3c33f0c0ff
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 24520277217
noncomputable def c1238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xce30c8c0e0ff70fd33f703200f40f1c3c7c3000c0c30c0c40fd
noncomputable def c1238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcffcfff33fc0ffc3fc3ff30ff3c33f0cc030f3b3ce0f0fc3f
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1238t⟩
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tl.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tr.values = true := by
  decide +kernel
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 24776277217
noncomputable def c1239t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x22b9bf18ca82800b9d7001ab9bf16c0540173797000a000103905a800058f000ab9bec8c0004df88c52a0a000ea740004df88b50000000ca040000000180414e00006000540000281000137d9a54a828000382
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2e6b9bc0058000), (unpackWindows 4 3 5 0x15054140028000), c1239t⟩
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239t.values = true := by
  decide +kernel
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 24840277217
noncomputable def c1240tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4031c0c40f1f3c0ff000c3c3033c3ff0
noncomputable def c1240tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c320ccb3320ff73fdc0f70fd33f4ffd
noncomputable def c1240tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1240tll c1240tlr
noncomputable def c1240trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cc030f0f3c3cc38ccec038c0e0c38fce
noncomputable def c1240trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c1240tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c1240trl c1240trr
noncomputable def c1240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1240tl c1240tr
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1240t⟩
theorem c1240tll_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tll.values = true := by
  decide +kernel
theorem c1240tlr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tlr.values = true := by
  decide +kernel
theorem c1240tl_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1240tll c1240tlr (by decide +kernel) c1240tll_closed c1240tlr_closed
theorem c1240trl_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240trl.values = true := by
  decide +kernel
theorem c1240trr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240trr.values = true := by
  decide +kernel
theorem c1240tr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c1240trl c1240trr (by decide +kernel) c1240trl_closed c1240trr_closed
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1240tl c1240tr (by decide +kernel) c1240tl_closed c1240tr_closed
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 25096277217
noncomputable def c1241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32303bcfd3ff7ffd03c70f100c3c30c0c4cfd
noncomputable def c1241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff0fccffcfccff3ffcfcff
noncomputable def c1241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1241tl c1241tr
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1241t⟩
theorem c1241tl_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tl.values = true := by
  decide +kernel
theorem c1241tr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tr.values = true := by
  decide +kernel
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1241tl c1241tr (by decide +kernel) c1241tl_closed c1241tr_closed
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 25160277217
noncomputable def c1242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f38ccef33bc32cff4c323038cfdc0f70fd03c4030f0c3031c3c7cfd
noncomputable def c1242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3fff0ffff330ff3f330cc3f33fcc0ff
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1242t⟩
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tl.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tr.values = true := by
  decide +kernel
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 25416277217
noncomputable def c1243tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f100c3c30c0c70f1
noncomputable def c1243tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cff4ffdfff7cfd03f70fd33f43fd
noncomputable def c1243tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1243tll c1243tlr
noncomputable def c1243trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcffce333bcce3f38c33
noncomputable def c1243trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c1243tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c1243trl c1243trr
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1243t⟩
theorem c1243tll_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tll.values = true := by
  decide +kernel
theorem c1243tlr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tlr.values = true := by
  decide +kernel
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1243tll c1243tlr (by decide +kernel) c1243tll_closed c1243tlr_closed
theorem c1243trl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243trl.values = true := by
  decide +kernel
theorem c1243trr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243trr.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c1243trl c1243trr (by decide +kernel) c1243trl_closed c1243trr_closed
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 2568293297
noncomputable def c1244tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0c3c0cf000c3c3003c3cf0
noncomputable def c1244tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7031cf30fccff300f1
noncomputable def c1244tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1244tll c1244tlr
noncomputable def c1244trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff43fdcff4ffdc3f4cfd00f703d03f7cfd
noncomputable def c1244trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3cfce3038ccef33bfce
noncomputable def c1244tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1244trl c1244trr
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1244t⟩
theorem c1244tll_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tll.values = true := by
  decide +kernel
theorem c1244tlr_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tlr.values = true := by
  decide +kernel
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1244tll c1244tlr (by decide +kernel) c1244tll_closed c1244tlr_closed
theorem c1244trl_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244trl.values = true := by
  decide +kernel
theorem c1244trr_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244trr.values = true := by
  decide +kernel
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1244trl c1244trr (by decide +kernel) c1244trl_closed c1244trr_closed
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 3848293297
noncomputable def c1245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e033cc32c3c4cfd0038031c0c43cc00c3c30cf300f1
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1245t⟩
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  decide +kernel
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 7688293297
noncomputable def c1246tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f1033c400f1f0f30c031303c7c33000f300330000c0f03030cc0c3cc
noncomputable def c1246tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfc033cf30ecc038330efcc3b30fdcc0cbfcf1cf3c4fcf10c3f4300e
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1246t⟩
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tl.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tr.values = true := by
  decide +kernel
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 10248293297
noncomputable def c1247tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf30ff0ffc03ccf3c03f000c3c3033c33f0
noncomputable def c1247tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dcfc4ff1ffc70f1ff3303103c43f1
noncomputable def c1247tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1247tll c1247tlr
noncomputable def c1247trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c320ccb332cff4ffd33f7cfd0ff7ffd
noncomputable def c1247trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3cfce3038ccef33bfce
noncomputable def c1247tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1247trl c1247trr
noncomputable def c1247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1247tl c1247tr
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1247t⟩
theorem c1247tll_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tll.values = true := by
  decide +kernel
theorem c1247tlr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tlr.values = true := by
  decide +kernel
theorem c1247tl_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1247tll c1247tlr (by decide +kernel) c1247tll_closed c1247tlr_closed
theorem c1247trl_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247trl.values = true := by
  decide +kernel
theorem c1247trr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247trr.values = true := by
  decide +kernel
theorem c1247tr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1247trl c1247trr (by decide +kernel) c1247trl_closed c1247trr_closed
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1247tl c1247tr (by decide +kernel) c1247tl_closed c1247tr_closed
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 15368293297
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4fccff33031c3303cc00c3c3003333cc
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc0e00fc0fff3f4c32c3c4c3d33f7c32
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 16648293297
noncomputable def c1249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e03ff0f133f4c32cf3303100c3c300f300f1
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1249t⟩
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  decide +kernel
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 20488293297
noncomputable def c1250tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccfc0ff0ffc3cf000c3c3033c03f0
noncomputable def c1250tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f13f33fccc0c70f1
noncomputable def c1250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1250tll c1250tlr
noncomputable def c1250trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cff4ffdfff7cfdc0f70fd33f43fd
noncomputable def c1250trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffffce333bcce3f380ff
noncomputable def c1250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1250trl c1250trr
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1250t⟩
theorem c1250tll_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tll.values = true := by
  decide +kernel
theorem c1250tlr_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tlr.values = true := by
  decide +kernel
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1250tll c1250tlr (by decide +kernel) c1250tll_closed c1250tlr_closed
theorem c1250trl_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250trl.values = true := by
  decide +kernel
theorem c1250trr_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250trr.values = true := by
  decide +kernel
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1250trl c1250trr (by decide +kernel) c1250trl_closed c1250trr_closed
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 21768293297
noncomputable def c1251tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccfc0ff0ffc3cf000c3c3033c03f0
noncomputable def c1251tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f13f33fccc0c70f1
noncomputable def c1251tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1251tll c1251tlr
noncomputable def c1251trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cff4ffdfff7cfdc0f70fd33f43fd
noncomputable def c1251trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffffce333bcce3f380ff
noncomputable def c1251tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1251trl c1251trr
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1251t⟩
theorem c1251tll_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tll.values = true := by
  decide +kernel
theorem c1251tlr_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tlr.values = true := by
  decide +kernel
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1251tll c1251tlr (by decide +kernel) c1251tll_closed c1251tlr_closed
theorem c1251trl_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251trl.values = true := by
  decide +kernel
theorem c1251trr_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251trr.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1251trl c1251trr (by decide +kernel) c1251trl_closed c1251trr_closed
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1252M : Machine 4 := unpackMachine4 72293397
noncomputable def c1252tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc0f3f003fc0cff030fc033f0000c0f03000fc333f0
noncomputable def c1252tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff1300c400f103fc40fcc3ffc003cc30f30cfcc
noncomputable def c1252tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c1252tll c1252tlr
noncomputable def c1252trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff40ffd33ff7cffdcc3f4c3fd303f7c0fd0c3f7c3fd
noncomputable def c1252trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f033ff380f030fc0cf3cecc0c8300e0cf383fce
noncomputable def c1252tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212989) c1252trl c1252trr
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0xfcc3300), c1252t⟩
theorem c1252tll_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tll.values = true := by
  decide +kernel
theorem c1252tlr_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tlr.values = true := by
  decide +kernel
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c1252tll c1252tlr (by decide +kernel) c1252tll_closed c1252tlr_closed
theorem c1252trl_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252trl.values = true := by
  decide +kernel
theorem c1252trr_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252trr.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212989) c1252trl c1252trr (by decide +kernel) c1252trl_closed c1252trr_closed
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 136293397
noncomputable def c1253tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0ccfc00ff00ffc330f0000c0f0300c3c033f0
noncomputable def c1253tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f40ff133fc403f130f30c031003c4c3f1
noncomputable def c1253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c1253tll c1253tlr
noncomputable def c1253trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc038cffdcc0c8c3fd0c3f730fd00ff40ffd
noncomputable def c1253trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc0c0f030fc0c3fcecc33833ceccf3b3fce
noncomputable def c1253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1253trl c1253trr
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1253t⟩
theorem c1253tll_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253tll.values = true := by
  decide +kernel
theorem c1253tlr_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253tlr.values = true := by
  decide +kernel
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c1253tll c1253tlr (by decide +kernel) c1253tll_closed c1253tlr_closed
theorem c1253trl_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253trl.values = true := by
  decide +kernel
theorem c1253trr_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253trr.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1253trl c1253trr (by decide +kernel) c1253trl_closed c1253trr_closed
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 392293397
noncomputable def c1254tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca05576d62eac80154eac5d700550000281015401c5c5000045d2714000000006014538000180000127206015768e2eac8
noncomputable def c1254tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb58ba4acaabc5d26ba0000e93900c0028e2e92b2a8a0000e08002800050e2a8a000e2740553a4eba12aaf17562d4002c9c850e
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59781761) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x22eac5d2756201c5d27562e1c5d27200018000), (unpackWindows 5 3 5 0x1557015455140028000), c1254t⟩
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tl.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tr.values = true := by
  decide +kernel
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59781761) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 456293397
noncomputable def c1255tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4da32810001468ca04002aa8f9a001500000a0400000032810000aa3460005400715140000000060105380001800000f9b4600002be6f9a0
noncomputable def c1255tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2aa8d40e000a38aa88ca828000382000a0001038002be6d40e015137cded405451f37b5000147cda5400045546952a0a000e27405445547b5
noncomputable def c1255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81737365) c1255tl c1255tr
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x115528f9cdf300e2aa3df37aa8d7cda38a80018000), (unpackWindows 4 3 5 0x15054140028000), c1255t⟩
theorem c1255tl_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255tl.values = true := by
  decide +kernel
theorem c1255tr_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255tr.values = true := by
  decide +kernel
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81737365) c1255tl c1255tr (by decide +kernel) c1255tl_closed c1255tr_closed
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 712293397
noncomputable def c1256tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf133f30c03130f30fff000f300fcc0ffc0f3f003fc033f0000c0f030ccfc33ff0
noncomputable def c1256tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f3303ccc3f330cf3b30320c0383fce0fff40ffd33ff730fd303f430fd30ff73ffd
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1256t⟩
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tl.values = true := by
  decide +kernel
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tr.values = true := by
  decide +kernel
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 1032293397
noncomputable def c1257tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc33cf00cfc333f0cc3c00cf0000c0f0300c3c03cf0
noncomputable def c1257tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f400f100fc40ff100f30c3cccffc00ccc33330c031
noncomputable def c1257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1257tll c1257tlr
noncomputable def c1257trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0c8c3fd03ff4cffdcc3f4ccfd33cf4c0fd0c3f403fd
noncomputable def c1257trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfccf333303ccc3f330ff3803330c3383cce0cf383333
noncomputable def c1257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1257trl c1257trr
noncomputable def c1257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c1257tl c1257tr
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1257t⟩
theorem c1257tll_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tll.values = true := by
  decide +kernel
theorem c1257tlr_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tlr.values = true := by
  decide +kernel
theorem c1257tl_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1257tll c1257tlr (by decide +kernel) c1257tll_closed c1257tlr_closed
theorem c1257trl_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257trl.values = true := by
  decide +kernel
theorem c1257trr_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257trr.values = true := by
  decide +kernel
theorem c1257tr_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1257trl c1257trr (by decide +kernel) c1257trl_closed c1257trr_closed
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c1257tl c1257tr (by decide +kernel) c1257tl_closed c1257tr_closed
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 1096293397
noncomputable def c1258tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc003f00cfc333f0cc3c03cf0000c0f0300c3c33cf0
noncomputable def c1258tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f4c3f103fc4cff1300c400f1cffc003cc30f300cf1
noncomputable def c1258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1258tll c1258tlr
noncomputable def c1258trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0c8c3fd03ff4cffd033f4ccfd303f430fdcc3f403fd
noncomputable def c1258trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfccf3fce03ccc3f330cf3b33ce0fc3b30cecf3383fce
noncomputable def c1258tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1258trl c1258trr
noncomputable def c1258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c1258tl c1258tr
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1258t⟩
theorem c1258tll_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258tll.values = true := by
  decide +kernel
theorem c1258tlr_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258tlr.values = true := by
  decide +kernel
theorem c1258tl_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1258tll c1258tlr (by decide +kernel) c1258tll_closed c1258tlr_closed
theorem c1258trl_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258trl.values = true := by
  decide +kernel
theorem c1258trr_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258trr.values = true := by
  decide +kernel
theorem c1258tr_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1258trl c1258trr (by decide +kernel) c1258trl_closed c1258trr_closed
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c1258tl c1258tr (by decide +kernel) c1258tl_closed c1258tr_closed
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 1160293397
noncomputable def c1259tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xacd4a040002a3569501500000a0400000032810001568ca04002cd51aa0000b1ac6a8000046ad180000000006010538000180015001cd4500004d59ab8
noncomputable def c1259tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2cd59456000a39aae8c002800040e000b1ab50380004d57716001c39ab3740540e6a8e52a0a000e6740542a358b5015158d62d4a828000382
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90396309) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x26acd635546a01ce358cd518d5a39a80018000), (unpackWindows 4 3 5 0x15054140028000), c1259t⟩
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tl.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tr.values = true := by
  decide +kernel
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90396309) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 2568293497
noncomputable def c1260tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccfc0ff0ffc3cf000c3c3033c03f0
noncomputable def c1260tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f13ff3ffcc0c70f1
noncomputable def c1260tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1260tll c1260tlr
noncomputable def c1260trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cff4ffdfff7cfdc0f70fd33f43fd
noncomputable def c1260trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ffce333bcce3f38ccf
noncomputable def c1260tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1260trl c1260trr
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1260t⟩
theorem c1260tll_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tll.values = true := by
  decide +kernel
theorem c1260tlr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tlr.values = true := by
  decide +kernel
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1260tll c1260tlr (by decide +kernel) c1260tll_closed c1260tlr_closed
theorem c1260trl_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260trl.values = true := by
  decide +kernel
theorem c1260trr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260trr.values = true := by
  decide +kernel
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1260trl c1260trr (by decide +kernel) c1260trl_closed c1260trr_closed
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 3848293497
noncomputable def c1261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e333cc32c3c4cfdc038031c0c43fc00c3c30cff00f1
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1261t⟩
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  decide +kernel
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 8968293497
noncomputable def c1262tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f00f3c33cf00cfc330f0000c0f0300c3c00cf0
noncomputable def c1262tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03d003c403f103fc4c3fc0ffc33ff000ff0c031
noncomputable def c1262tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4080) c1262tll c1262tlr
noncomputable def c1262trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffd00ff4c3fd03ff730fd30cf4c0fd0c3f4ccfd
noncomputable def c1262trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccf0c33f30cf0f33c33ce0c03830ce0f3383fce
noncomputable def c1262tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1262trl c1262trr
noncomputable def c1262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c1262tl c1262tr
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xcc3300), c1262t⟩
theorem c1262tll_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262tll.values = true := by
  decide +kernel
theorem c1262tlr_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262tlr.values = true := by
  decide +kernel
theorem c1262tl_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4080) c1262tll c1262tlr (by decide +kernel) c1262tll_closed c1262tlr_closed
theorem c1262trl_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262trl.values = true := by
  decide +kernel
theorem c1262trr_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262trr.values = true := by
  decide +kernel
theorem c1262tr_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1262trl c1262trr (by decide +kernel) c1262trl_closed c1262trr_closed
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c1262tl c1262tr (by decide +kernel) c1262tl_closed c1262tr_closed
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 10248293497
noncomputable def c1263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330e333cc0e33f4c320c3b03103c43fc00c3c30cff30f1
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1263t⟩
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  decide +kernel
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 15368293497
noncomputable def c1264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4ffcfff3031f3f03fc00c3c3033f33fc
noncomputable def c1264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc0ef0fccfff3f4c32c3c7c3d33f7c32
noncomputable def c1264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1264tl c1264tr
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1264t⟩
theorem c1264tl_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tl.values = true := by
  decide +kernel
theorem c1264tr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tr.values = true := by
  decide +kernel
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1264tl c1264tr (by decide +kernel) c1264tl_closed c1264tr_closed
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 16648293497
noncomputable def c1265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc0e33fcc3233f7cfd30380f1fff3031cff0030f0c03fc3ff30f1
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1265t⟩
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  decide +kernel
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 20488293497
noncomputable def c1266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e33ff0f133f4c32cff303100c3c300ff00f1
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1266t⟩
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  decide +kernel
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 21768293497
noncomputable def c1267tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccfc0ff0ffc3cf000c3c3033c03f0
noncomputable def c1267tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f13ff3ffcc0c70f1
noncomputable def c1267tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1267tll c1267tlr
noncomputable def c1267trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cff4ffdfff7cfdc0f70fd33f43fd
noncomputable def c1267trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffffce333bcce3f38cff
noncomputable def c1267tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1267trl c1267trr
noncomputable def c1267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1267tl c1267tr
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1267t⟩
theorem c1267tll_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tll.values = true := by
  decide +kernel
theorem c1267tlr_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tlr.values = true := by
  decide +kernel
theorem c1267tl_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1267tll c1267tlr (by decide +kernel) c1267tll_closed c1267tlr_closed
theorem c1267trl_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267trl.values = true := by
  decide +kernel
theorem c1267trr_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267trr.values = true := by
  decide +kernel
theorem c1267tr_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1267trl c1267trr (by decide +kernel) c1267trl_closed c1267trr_closed
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1267tl c1267tr (by decide +kernel) c1267tl_closed c1267tr_closed
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 23048293497
noncomputable def c1268tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0ff0ffc03fcf3c03f000c3c3033c33f0
noncomputable def c1268tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dcfc4ff1ffc70f1fff303103c43f1
noncomputable def c1268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1268tll c1268tlr
noncomputable def c1268trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e3ff7ffd30c83fdc3f4cfdf3f73fd
noncomputable def c1268trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcfcef3383cecf3bfce
noncomputable def c1268tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1268trl c1268trr
noncomputable def c1268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1268tl c1268tr
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1268t⟩
theorem c1268tll_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tll.values = true := by
  decide +kernel
theorem c1268tlr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tlr.values = true := by
  decide +kernel
theorem c1268tl_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1268tll c1268tlr (by decide +kernel) c1268tll_closed c1268tlr_closed
theorem c1268trl_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268trl.values = true := by
  decide +kernel
theorem c1268trr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268trr.values = true := by
  decide +kernel
theorem c1268tr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1268trl c1268trr (by decide +kernel) c1268trl_closed c1268trr_closed
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1268tl c1268tr (by decide +kernel) c1268tl_closed c1268tr_closed
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 72293597
noncomputable def c1269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c330cb0f133f4c0ec0c43fccff00fc00c3c30c3f00f1
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1269t⟩
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  decide +kernel
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 136293597
noncomputable def c1270tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff1303f4c03100ff0c3fc003c40ff00ffc033f0000c0f030ccfc33ff0
noncomputable def c1270tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0f3fc30cf383fce03f0ccffdcc0c8c3fdcc3f403fd03ff4300e
noncomputable def c1270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1270tl c1270tr
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1270t⟩
theorem c1270tl_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tl.values = true := by
  decide +kernel
theorem c1270tr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tr.values = true := by
  decide +kernel
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1270tl c1270tr (by decide +kernel) c1270tl_closed c1270tr_closed
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 200293597
noncomputable def c1271tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc0fff003fc0cff00ffc033f0ccfc003f0000c0f03030fc0f3f0
noncomputable def c1271tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f7c0fdcffc400fdc03f400f103fc4cffc30ff00ffc300c43ff1
noncomputable def c1271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c1271tll c1271tlr
noncomputable def c1271trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfff7303233ff7cffd0fff7c3fd03ff703fdcc3f403fd30ff70ffd
noncomputable def c1271trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc3cff0c3fce3ff380fc33cf380fce00f38c3ce0cf38cfce
noncomputable def c1271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1271trl c1271trr
noncomputable def c1271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1271tl c1271tr
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0xfcc3300), c1271t⟩
theorem c1271tll_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tll.values = true := by
  decide +kernel
theorem c1271tlr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tlr.values = true := by
  decide +kernel
theorem c1271tl_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c1271tll c1271tlr (by decide +kernel) c1271tll_closed c1271tlr_closed
theorem c1271trl_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271trl.values = true := by
  decide +kernel
theorem c1271trr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271trr.values = true := by
  decide +kernel
theorem c1271tr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1271trl c1271trr (by decide +kernel) c1271trl_closed c1271trr_closed
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1271tl c1271tr (by decide +kernel) c1271tl_closed c1271tr_closed
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 392293597
noncomputable def c1272tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc0033c03fc033f0ccfc03ff00f3c030f0cc3c00330000c0f03003cc33cf0
noncomputable def c1272tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcff1300f4c3f1033c4ccf103fc4c031003c403fc03cf0cf3c30ff0c0f1
noncomputable def c1272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c1272tll c1272tlr
noncomputable def c1272trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3b330e0c038cffdcc0cb300e30ff4ccfd00ff430fd33cf4c0fdcc3f40ffd
noncomputable def c1272trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc3cff0f3cc30330c3cc303f0f33ce0ff3b3ccecfc3b30ce0cf3b3fce
noncomputable def c1272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c1272trl c1272trr
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1272t⟩
theorem c1272tll_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tll.values = true := by
  decide +kernel
theorem c1272tlr_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tlr.values = true := by
  decide +kernel
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c1272tll c1272tlr (by decide +kernel) c1272tll_closed c1272tlr_closed
theorem c1272trl_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272trl.values = true := by
  decide +kernel
theorem c1272trr_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272trr.values = true := by
  decide +kernel
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c1272trl c1272trr (by decide +kernel) c1272trl_closed c1272trr_closed
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 456293597
noncomputable def c1273tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4da32810001468ca04002ae8f9a001500000a0400000032810000ba3460005400715940000000060105380001800000f9b4600002be6f9a0
noncomputable def c1273tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ae8d40e000a38ae88ca828000382000a0001038002be6d40e015137cded405451f37b5000147cda5400045746952a0a000e27405445747b5
noncomputable def c1273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81737365) c1273tl c1273tr
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x115d28f9cdf300e2ba3df37ae8d7cda38ac0018000), (unpackWindows 4 3 5 0x15054140028000), c1273t⟩
theorem c1273tl_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273tl.values = true := by
  decide +kernel
theorem c1273tr_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273tr.values = true := by
  decide +kernel
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81737365) c1273tl c1273tr (by decide +kernel) c1273tl_closed c1273tr_closed
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 520293597
noncomputable def c1274tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30ff003fcc0ff33ff033fc03ff03ffc00ff0ccfc0f3f0cc3c000303c0c030f00cfc30ff0
noncomputable def c1274tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3f4c0fdf03f73ff133fc43ff1300f40ff100fc703f1003c70ffc33ff0c031c03c70ff1
noncomputable def c1274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c1274tll c1274tlr
noncomputable def c1274trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfcc8cf320fcc80f32cfff73032c3ccbcffdc3ff4cffdf0ff403fdc0ff4c3fd03ff43ffd
noncomputable def c1274trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fc333f0c3fc303f0f3fce3ff3b0fc33cf3833ceccf38cf0e03c3b0f0e0c3383fce
noncomputable def c1274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1274trl c1274trr
noncomputable def c1274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c1274tl c1274tr
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1274t⟩
theorem c1274tll_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tll.values = true := by
  decide +kernel
theorem c1274tlr_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tlr.values = true := by
  decide +kernel
theorem c1274tl_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c1274tll c1274tlr (by decide +kernel) c1274tll_closed c1274tlr_closed
theorem c1274trl_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274trl.values = true := by
  decide +kernel
theorem c1274trr_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274trr.values = true := by
  decide +kernel
theorem c1274tr_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1274trl c1274trr (by decide +kernel) c1274trl_closed c1274trr_closed
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c1274tl c1274tr (by decide +kernel) c1274tl_closed c1274tr_closed
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 840293597
noncomputable def c1275tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff003fc03ff0cffc333f0000c0f0300cfc0f3f0
noncomputable def c1275tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f40ff1303f4c03130ff00ffc33ff000f1
noncomputable def c1275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c1275tll c1275tlr
noncomputable def c1275trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfff7cffd0fff40ffdcc3f4c3fdf0ff4cffd
noncomputable def c1275trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcc0ff30ffcc3fce0c03833ce3cf38ffce
noncomputable def c1275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1275trl c1275trr
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0xfcc3300), c1275t⟩
theorem c1275tll_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275tll.values = true := by
  decide +kernel
theorem c1275tlr_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275tlr.values = true := by
  decide +kernel
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c1275tll c1275tlr (by decide +kernel) c1275tll_closed c1275tlr_closed
theorem c1275trl_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275trl.values = true := by
  decide +kernel
theorem c1275trr_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275trr.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1275trl c1275trr (by decide +kernel) c1275trl_closed c1275trr_closed
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 1032293597
noncomputable def c1276tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031003c40ffc00ff0c3fc33ff00ff00ffc033f0000c0f030ccfc33ff0
noncomputable def c1276tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff3cffcc3fce0c03833ce03fcc0ffd33ff730fd303f430fd30ff73032
noncomputable def c1276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1276tl c1276tr
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1276t⟩
theorem c1276tl_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tl.values = true := by
  decide +kernel
theorem c1276tr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tr.values = true := by
  decide +kernel
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1276tl c1276tr (by decide +kernel) c1276tl_closed c1276tr_closed
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 1096293597
noncomputable def c1277tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c40ff100ff0c3fc300c40ff00ffc033f0000c0f030ccfc33ff0
noncomputable def c1277tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcf3ff30cf383fce03fcccffdcc0c8c3fd0c3f730fd03ff4300e
noncomputable def c1277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1277tl c1277tr
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1277t⟩
theorem c1277tl_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tl.values = true := by
  decide +kernel
theorem c1277tr_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tr.values = true := by
  decide +kernel
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1277tl c1277tr (by decide +kernel) c1277tl_closed c1277tr_closed
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 1160293597
noncomputable def c1278tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbcd4a040002e3569501500000a0400000032810001568ca04002cd71aa0000b1ac6a8000046ad180000000006010538000180015001cd6500004d79ab8
noncomputable def c1278tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2cd79456000a39aee8c002800040e000b1ab50380004d77716001c39af3740540e6b8e52a0a000e6740542e358b5015158d62d4a828000382
noncomputable def c1278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90396309) c1278tl c1278tr
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x26bcd6355c6a01ce358cd718d5a39ac0018000), (unpackWindows 4 3 5 0x15054140028000), c1278t⟩
theorem c1278tl_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tl.values = true := by
  decide +kernel
theorem c1278tr_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tr.values = true := by
  decide +kernel
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90396309) c1278tl c1278tr (by decide +kernel) c1278tl_closed c1278tr_closed
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 8301217
noncomputable def c1279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303dc3f4ff10fc73f1ffc70f133c703100c3c3003c7cf1
noncomputable def c1279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3bfcef038ccef33bffd30cb3fdf3f43fd3ff4c0e
noncomputable def c1279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1279tl c1279tr
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1279t⟩
theorem c1279tl_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tl.values = true := by
  decide +kernel
theorem c1279tr_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tr.values = true := by
  decide +kernel
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1279tl c1279tr (by decide +kernel) c1279tl_closed c1279tr_closed
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 1288309297
noncomputable def c1280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f0f3b3cecfc8c320fc8c0e03f40f1c3c4ccc00c3c30c0c4cfd
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1280t⟩
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  decide +kernel
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 2568309297
noncomputable def c1281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03c3cecf3b3f230c83f230380fd03c70f100c4030f0c0cccc0c4cfd
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1281t⟩
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  decide +kernel
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 3848309297
noncomputable def c1282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc3c40fdc3f7cccc0c7c3000c0c3033300f1
noncomputable def c1282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcec03c3cecf38fce3fcbff230c83f2cfc8c0e
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1282t⟩
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tl.values = true := by
  decide +kernel
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tr.values = true := by
  decide +kernel
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 7688309297
noncomputable def c1283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f40f1c3c40fd3333ccc00c0c30f0c3031
noncomputable def c1283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcec03c3cecf38fce3fcbff230c83f2cfc8c0e
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1283t⟩
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tl.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tr.values = true := by
  decide +kernel
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 8968309297
noncomputable def c1284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd03c70f103f703130c4ccc00c3c30f333c31
noncomputable def c1284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3b00f0f3b3ce3f38ff2ffc83f230cbc32cfc8c0e
noncomputable def c1284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1284tl c1284tr
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1284t⟩
theorem c1284tl_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tl.values = true := by
  decide +kernel
theorem c1284tr_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tr.values = true := by
  decide +kernel
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1284tl c1284tr (by decide +kernel) c1284tl_closed c1284tr_closed
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 10248309297
noncomputable def c1285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f0f3b3cecfc8c320fc8c0e03f40f1c3c4ccc00c3c30c0c4cfd
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1285t⟩
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  decide +kernel
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 14088309297
noncomputable def c1286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f40f1c3c40fd3333ccc00c0c30f0c3031
noncomputable def c1286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcec0fc3cecf38fce3fcbff230c83f2cfc8c0e
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1286t⟩
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tl.values = true := by
  decide +kernel
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tr.values = true := by
  decide +kernel
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 15368309297
noncomputable def c1287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc3c40fdc3f703130c4ccc00c3c30f3300f1
noncomputable def c1287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcec0fc3cecf38fce3fcbff2f0c83f2cfc8c0e
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1287t⟩
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tl.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tr.values = true := by
  decide +kernel
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 16648309297
noncomputable def c1288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f0f3b3cecfc8c320fc8c0e03f40f1c3c4ccc00c3c30c0c4cfd
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1288t⟩
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288t.values = true := by
  decide +kernel
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 20488309297
noncomputable def c1289tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf333ff03333cf000c3c3033c0ff0
noncomputable def c1289tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70fd33f70f1ff3303103c40fd
noncomputable def c1289tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1289tll c1289tlr
noncomputable def c1289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fcfce0f3b3ceff3bff2cfc8ff230cb3fd3ff7ffd0fc8c0e
noncomputable def c1289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1289tl c1289tr
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1289t⟩
theorem c1289tll_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tll.values = true := by
  decide +kernel
theorem c1289tlr_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tlr.values = true := by
  decide +kernel
theorem c1289tl_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1289tll c1289tlr (by decide +kernel) c1289tll_closed c1289tlr_closed
theorem c1289tr_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tr.values = true := by
  decide +kernel
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1289tl c1289tr (by decide +kernel) c1289tl_closed c1289tr_closed
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 21768309297
noncomputable def c1290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd33c7cf103f703103c4ccc00c3c30f3330f1
noncomputable def c1290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3b03f0f3b3ce3f3bff2303b3f230c83f23fcbc0e
noncomputable def c1290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1290tl c1290tr
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1290t⟩
theorem c1290tl_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tl.values = true := by
  decide +kernel
theorem c1290tr_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tr.values = true := by
  decide +kernel
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1290tl c1290tr (by decide +kernel) c1290tl_closed c1290tr_closed
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 1288309497
noncomputable def c1291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd33f7cf1c3c4cf103f7cfcc0c7c3000c303033f00f1
noncomputable def c1291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3bc0f0f3b3ce3f3bff2303b3f230c83f23fcbc0e
noncomputable def c1291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1291tl c1291tr
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1291t⟩
theorem c1291tl_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tl.values = true := by
  decide +kernel
theorem c1291tr_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tr.values = true := by
  decide +kernel
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1291tl c1291tr (by decide +kernel) c1291tl_closed c1291tr_closed
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 2568309497
noncomputable def c1292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70f103f70fdf3f303100c3c3033f00f1
noncomputable def c1292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03f3ce3f3bfceffc8c0e0fcb3f23fc83ce
noncomputable def c1292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1292tl c1292tr
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1292t⟩
theorem c1292tl_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tl.values = true := by
  decide +kernel
theorem c1292tr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tr.values = true := by
  decide +kernel
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1292tl c1292tr (by decide +kernel) c1292tl_closed c1292tr_closed
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 3848309497
noncomputable def c1293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc3c40fdc3f7cfcc0c7c3000c0c3033f00f1
noncomputable def c1293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcef03c3cecf38fce3fcbff230c83f2cfc8c0e
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1293t⟩
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tl.values = true := by
  decide +kernel
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tr.values = true := by
  decide +kernel
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 10248309497
noncomputable def c1294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f0f3b3cecfc8c320fc8c0e03f40f1c3c4cfc00c3c30c0c4cfd
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1294t⟩
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  decide +kernel
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 14088309497
noncomputable def c1295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70f103f70fdf3f303100c3c3033f00f1
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ff3ce3f3bfceffc8c0e0fcb3f23fc83ce
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1295t⟩
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tl.values = true := by
  decide +kernel
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 15368309497
noncomputable def c1296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc3c40fdc3f7031f0c4cfc00c3c30f3f00f1
noncomputable def c1296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcef0fc3cecf38fce3fcbff2f0c83f2cfc8c0e
noncomputable def c1296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1296tl c1296tr
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1296t⟩
theorem c1296tl_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tl.values = true := by
  decide +kernel
theorem c1296tr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tr.values = true := by
  decide +kernel
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1296tl c1296tr (by decide +kernel) c1296tl_closed c1296tr_closed
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 16648309497
noncomputable def c1297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70f103f70fdf3f303100c3c3033f00f1
noncomputable def c1297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcef0fc3cecf38fce3fcbff2f0c83f2cfc8c0e
noncomputable def c1297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1297tl c1297tr
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1297t⟩
theorem c1297tl_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tl.values = true := by
  decide +kernel
theorem c1297tr_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tr.values = true := by
  decide +kernel
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1297tl c1297tr (by decide +kernel) c1297tl_closed c1297tr_closed
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 20488309497
noncomputable def c1298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f0f3b3cecfc8c320fc8c0e03f40f1c3c4cfc00c3c30c0c4cfd
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1298t⟩
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  decide +kernel
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 21768309497
noncomputable def c1299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f0f3b3cecfc8c320fc8c0e03f40f1c3c4cfc00c3c30c0c4cfd
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1299t⟩
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  decide +kernel
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 1288317237
noncomputable def c1300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf33f4c32303b03103c400c00c3c3003330f1
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1300t⟩
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  decide +kernel
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 1288317277
noncomputable def c1301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c00e33f4c32303b03103c40cc00c3c3000c70f1
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1301t⟩
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  decide +kernel
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 1288317297
noncomputable def c1302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf30c8c0e003c0f1c3c40cc00c3c30c0c4cfd
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1302t⟩
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  decide +kernel
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 1288317337
noncomputable def c1303tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf10f3c4c0f1300c400f1f03c7c330003300330000c0f03030cc300cc
noncomputable def c1303tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cff0f3ff30e0cc38f30e00f3f30320c03830fd3f3c7fcf1cc3f7300e
noncomputable def c1303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c1303tl c1303tr
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1303t⟩
theorem c1303tl_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tl.values = true := by
  decide +kernel
theorem c1303tr_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tr.values = true := by
  decide +kernel
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c1303tl c1303tr (by decide +kernel) c1303tl_closed c1303tr_closed
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 1288317357
noncomputable def c1304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c70310cc7331f0300cc00c3c300030031
noncomputable def c1304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3ccf230f4cfd30c8c0e
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1304t⟩
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tl.values = true := by
  decide +kernel
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tr.values = true := by
  decide +kernel
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 1288317437
noncomputable def c1305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf33f4c32303b03103c4c3c00c3c3003f30f1
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1305t⟩
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305t.values = true := by
  decide +kernel
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 1288317457
noncomputable def c1306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4c3103c70f103f30fc00c3c3000f3031
noncomputable def c1306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf30380cff3f4c32f0cb0cf
noncomputable def c1306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1306tl c1306tr
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1306t⟩
theorem c1306tl_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tl.values = true := by
  decide +kernel
theorem c1306tr_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tr.values = true := by
  decide +kernel
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1306tl c1306tr (by decide +kernel) c1306tl_closed c1306tr_closed
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 1288317477
noncomputable def c1307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3ccfd30c8c0ec0c40f100c3c3003f30f1
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1307t⟩
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307t.values = true := by
  decide +kernel
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 1288317497
noncomputable def c1308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf103f30fc00c3030f0c3031
noncomputable def c1308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3fc0ef3f4c323038c0f
noncomputable def c1308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1308tl c1308tr
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1308t⟩
theorem c1308tl_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tl.values = true := by
  decide +kernel
theorem c1308tr_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tr.values = true := by
  decide +kernel
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1308tl c1308tr (by decide +kernel) c1308tl_closed c1308tr_closed
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 2760317217
noncomputable def c1309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c403d03f703100c3c3000c40f1
noncomputable def c1309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf0f0f3c30f3c0c30038c0e033b0c3
noncomputable def c1309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1309tl c1309tr
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1309t⟩
theorem c1309tl_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tl.values = true := by
  decide +kernel
theorem c1309tr_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tr.values = true := by
  decide +kernel
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1309tl c1309tr (by decide +kernel) c1309tl_closed c1309tr_closed
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 2824317217
noncomputable def c1310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c403d03f703100c3c3000c40f1
noncomputable def c1310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf003c0cf0f3c3c330380c3c30f3c3
noncomputable def c1310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1310tl c1310tr
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1310t⟩
theorem c1310tl_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tl.values = true := by
  decide +kernel
theorem c1310tr_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tr.values = true := by
  decide +kernel
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1310tl c1310tr (by decide +kernel) c1310tl_closed c1310tr_closed
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 3080317217
noncomputable def c1311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff4cfd0ff40fd0fc703dc3f40f1ffc3031f3c0030f0c0cf03fc30f1
noncomputable def c1311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cf3f0c3cf0f0cfce330f3c3cc38c0e0c3b33230c83323cc8cce
noncomputable def c1311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1311tl c1311tr
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1311t⟩
theorem c1311tl_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tl.values = true := by
  decide +kernel
theorem c1311tr_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tr.values = true := by
  decide +kernel
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1311tl c1311tr (by decide +kernel) c1311tl_closed c1311tr_closed
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 3400317217
noncomputable def c1312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8c0ec3f4cfdf3f70f1c0f703100c3c3003c40fd
noncomputable def c1312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfffcc3cfcf3c3f3cfcccf3333bccef3ccff3
noncomputable def c1312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1312tl c1312tr
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1312t⟩
theorem c1312tl_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tl.values = true := by
  decide +kernel
theorem c1312tr_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tr.values = true := by
  decide +kernel
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1312tl c1312tr (by decide +kernel) c1312tl_closed c1312tr_closed
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 3464317217
noncomputable def c1313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8c0ec3f4cfdf3f70f1c0f703100c3c3003c40fd
noncomputable def c1313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3fff3f03f3f3f3cc3f33fccccf
noncomputable def c1313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1313tl c1313tr
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1313t⟩
theorem c1313tl_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tl.values = true := by
  decide +kernel
theorem c1313tr_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tr.values = true := by
  decide +kernel
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1313tl c1313tr (by decide +kernel) c1313tl_closed c1313tr_closed
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 3656317217
noncomputable def c1314tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f100c3c30c0c70f1
noncomputable def c1314tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdc0f40fdc3f7cfd
noncomputable def c1314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1314tll c1314tlr
noncomputable def c1314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fff3cfccff30f3fcf3ff38cf3f338c323038cce3f383f3
noncomputable def c1314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1314tl c1314tr
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1314t⟩
theorem c1314tll_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tll.values = true := by
  decide +kernel
theorem c1314tlr_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tlr.values = true := by
  decide +kernel
theorem c1314tl_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1314tll c1314tlr (by decide +kernel) c1314tll_closed c1314tlr_closed
theorem c1314tr_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tr.values = true := by
  decide +kernel
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1314tl c1314tr (by decide +kernel) c1314tl_closed c1314tr_closed
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 3976317217
noncomputable def c1315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf030cc0e033b0c333f70f100f703100c3c3003c4c32
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1315t⟩
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315t.values = true := by
  decide +kernel
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 4040317217
noncomputable def c1316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0c30f3c0ce0038c0e030ccfdc3c403dc0c4030f0c003103c4c32
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1316t⟩
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316t.values = true := by
  decide +kernel
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 4104317217
noncomputable def c1317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3230cb0fd00f40fd33f703103c7c3000c0c3000c70f1
noncomputable def c1317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf003c0cfc33c3c3cf0c0c330380cec30cfc3
noncomputable def c1317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1317tl c1317tr
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1317t⟩
theorem c1317tl_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tl.values = true := by
  decide +kernel
theorem c1317tr_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tr.values = true := by
  decide +kernel
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1317tl c1317tr (by decide +kernel) c1317tl_closed c1317tr_closed
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 4232317217
noncomputable def c1318tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f1f0cc0c031003c70330000c0f03000cc0c330
noncomputable def c1318tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c43cf1cf3c4ccf1f03c40cf1c33c7ccf1
noncomputable def c1318tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c1318tll c1318tlr
noncomputable def c1318trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30ecc038330eccc3b3032000f430fdcc3f4300e
noncomputable def c1318trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f3f03cf30f3f00c30033b00ce0030c03cf
noncomputable def c1318tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c1318trl c1318trr
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1318t⟩
theorem c1318tll_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tll.values = true := by
  decide +kernel
theorem c1318tlr_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tlr.values = true := by
  decide +kernel
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c1318tll c1318tlr (by decide +kernel) c1318tll_closed c1318tlr_closed
theorem c1318trl_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318trl.values = true := by
  decide +kernel
theorem c1318trr_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318trr.values = true := by
  decide +kernel
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c1318trl c1318trr (by decide +kernel) c1318trl_closed c1318trr_closed
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 4360317217
noncomputable def c1319tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ffc303103c7cf000c3c3033c0ff0
noncomputable def c1319tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff70fd00f703d03f4cfd
noncomputable def c1319tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1319tll c1319tlr
noncomputable def c1319trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cecc380ce3338c0e0ccb3323cc830e
noncomputable def c1319trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cfc30f3c3c3030f0c3330f3c3
noncomputable def c1319tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1319trl c1319trr
noncomputable def c1319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1319tl c1319tr
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1319t⟩
theorem c1319tll_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tll.values = true := by
  decide +kernel
theorem c1319tlr_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tlr.values = true := by
  decide +kernel
theorem c1319tl_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1319tll c1319tlr (by decide +kernel) c1319tll_closed c1319tlr_closed
theorem c1319trl_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319trl.values = true := by
  decide +kernel
theorem c1319trr_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319trr.values = true := by
  decide +kernel
theorem c1319tr_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1319trl c1319trr (by decide +kernel) c1319trl_closed c1319trr_closed
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1319tl c1319tr (by decide +kernel) c1319tl_closed c1319tr_closed
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 4424317217
noncomputable def c1320tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800060e2b1c000e138ac2800399d001cba5e794ac2800038201580000a04000000328100000000601853800018003b205d2fa18e8000058d
noncomputable def c1320tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2b1c002e90c002ae9aa3300014bcf4ec0560174d3b000179e900c05600737170000842100c000690840300013d2100c0005354717
noncomputable def c1320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1927916754) c1320tl c1320tr
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xba6af3d2e9702e94bcc005cf48d21084200018000), (unpackWindows 6 3 5 0xac7000e015856140028000), c1320t⟩
theorem c1320tl_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tl.values = true := by
  decide +kernel
theorem c1320tr_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tr.values = true := by
  decide +kernel
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1927916754) c1320tl c1320tr (by decide +kernel) c1320tl_closed c1320tr_closed
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 4616317217
noncomputable def c1321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c403d30f703100c3c3000c40f1
noncomputable def c1321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3c0f30038c0e033b0f3
noncomputable def c1321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1321tl c1321tr
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1321t⟩
theorem c1321tl_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tl.values = true := by
  decide +kernel
theorem c1321tr_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tr.values = true := by
  decide +kernel
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1321tl c1321tr (by decide +kernel) c1321tl_closed c1321tr_closed
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 4680317217
noncomputable def c1322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf03ccc0e033b0f333f70f100f703100c3c3003c4c32
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1322t⟩
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322t.values = true := by
  decide +kernel
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 4744317217
noncomputable def c1323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300ec0c8c3233f40fdc3f7cfdc3c703103c7c3000c0c3000c403d
noncomputable def c1323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33cc0f333c3cf3fcc3f3cfcc0f3033b0cec3cfff3
noncomputable def c1323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1323tl c1323tr
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1323t⟩
theorem c1323tl_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tl.values = true := by
  decide +kernel
theorem c1323tr_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tr.values = true := by
  decide +kernel
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1323tl c1323tr (by decide +kernel) c1323tl_closed c1323tr_closed
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 4936317217
noncomputable def c1324tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf73f13fc7ff103c70f100c3c30c0c43f1
noncomputable def c1324tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cff4ffdfff7cfd03f70fd33f43fd
noncomputable def c1324tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1324tll c1324tlr
noncomputable def c1324trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccfceff380f3f3383ce033b0ce333b3ce
noncomputable def c1324trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cff3f3cc3f3cfcfff3
noncomputable def c1324tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1324trl c1324trr
noncomputable def c1324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1324tl c1324tr
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1324t⟩
theorem c1324tll_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tll.values = true := by
  decide +kernel
theorem c1324tlr_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tlr.values = true := by
  decide +kernel
theorem c1324tl_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1324tll c1324tlr (by decide +kernel) c1324tll_closed c1324tlr_closed
theorem c1324trl_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324trl.values = true := by
  decide +kernel
theorem c1324trr_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324trr.values = true := by
  decide +kernel
theorem c1324tr_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1324trl c1324trr (by decide +kernel) c1324trl_closed c1324trr_closed
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1324tl c1324tr (by decide +kernel) c1324tl_closed c1324tr_closed
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 5064317217
noncomputable def c1325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80fd33f43fd03c70f100c3c30c0c403d
noncomputable def c1325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfcfccff30f3f0f303383ce03cc3f3
noncomputable def c1325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1325tl c1325tr
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1325t⟩
theorem c1325tl_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tl.values = true := by
  decide +kernel
theorem c1325tr_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tr.values = true := by
  decide +kernel
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1325tl c1325tr (by decide +kernel) c1325tl_closed c1325tr_closed
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 5192317217
noncomputable def c1326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c00f3038003033f0f133f703100c3c3003c4c32
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1326t⟩
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326t.values = true := by
  decide +kernel
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 5256317217
noncomputable def c1327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf003cc0e000c0cf33f40f1c3c403100c3c30c0c4c32
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1327t⟩
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327t.values = true := by
  decide +kernel
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 5320317217
noncomputable def c1328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3230cb0fd00f40fd33f703103c7c3000c0c3000c70f1
noncomputable def c1328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c00fcf0cfc3033c0c3c30f0ce30380ce000c3c3
noncomputable def c1328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1328tl c1328tr
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1328t⟩
theorem c1328tl_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tl.values = true := by
  decide +kernel
theorem c1328tr_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tr.values = true := by
  decide +kernel
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1328tl c1328tr (by decide +kernel) c1328tl_closed c1328tr_closed
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 5512317217
noncomputable def c1329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4cf1f3c4cfdc0c40f100c3030f0c30f1
noncomputable def c1329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf003c0cf303bc0e000f0cf
noncomputable def c1329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1329tl c1329tr
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1329t⟩
theorem c1329tl_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tl.values = true := by
  decide +kernel
theorem c1329tr_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tr.values = true := by
  decide +kernel
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1329tl c1329tr (by decide +kernel) c1329tl_closed c1329tr_closed
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 5576317217
noncomputable def c1330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf003cc0e000c0cf33f40f1c3c403100c3c30c0c4c32
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1330t⟩
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330t.values = true := by
  decide +kernel
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 5640317217
noncomputable def c1331tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13fc3ff0c0c4cf000c0c30f0c3cf0
noncomputable def c1331tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320ff73fd3ff70fd0fc703d03f4cfd
noncomputable def c1331tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1331tll c1331tlr
noncomputable def c1331trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce0c3b30e3338f3230c8332ccc8c0e
noncomputable def c1331trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3c0cf0f3cfc3330c3c3cf0c00f
noncomputable def c1331tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1331trl c1331trr
noncomputable def c1331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1331tl c1331tr
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1331t⟩
theorem c1331tll_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tll.values = true := by
  decide +kernel
theorem c1331tlr_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tlr.values = true := by
  decide +kernel
theorem c1331tl_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1331tll c1331tlr (by decide +kernel) c1331tll_closed c1331tlr_closed
theorem c1331trl_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331trl.values = true := by
  decide +kernel
theorem c1331trr_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331trr.values = true := by
  decide +kernel
theorem c1331tr_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1331trl c1331trr (by decide +kernel) c1331trl_closed c1331trr_closed
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1331tl c1331tr (by decide +kernel) c1331tl_closed c1331tr_closed
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 5896317217
noncomputable def c1332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4cfdf3f4c3100c3c30c0c40f1
noncomputable def c1332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf3038033003f0cf
noncomputable def c1332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1332tl c1332tr
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1332t⟩
theorem c1332tl_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tl.values = true := by
  decide +kernel
theorem c1332tr_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tr.values = true := by
  decide +kernel
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1332tl c1332tr (by decide +kernel) c1332tl_closed c1332tr_closed
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 5960317217
noncomputable def c1333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c00f3038033033f0f133f703100c3c3003c4c32
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1333t⟩
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333t.values = true := by
  decide +kernel
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 6216317217
noncomputable def c1334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c00f3038033033f0f133f703100c3c3003c4c32
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1334t⟩
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  decide +kernel
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 7816317217
noncomputable def c1335tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330fd303f430fd33cf4c3f1300f400fd003c73f30300c40f30000c0f0300fcc00cf1
noncomputable def c1335tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3cfccf0c03cf00f0c3cc3cf30c33c30c30f30cecf338300e333f730320fc3b30c3
noncomputable def c1335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1335tl c1335tr
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1335t⟩
theorem c1335tl_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tl.values = true := by
  decide +kernel
theorem c1335tr_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tr.values = true := by
  decide +kernel
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1335tl c1335tr (by decide +kernel) c1335tl_closed c1335tr_closed
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 7880317217
noncomputable def c1336tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca065dc0eb0bc801580000a07b890000281000a3ac2ec008c0eb0bc8000000006018538000180914e00006019dc0eb0bc8
noncomputable def c1336tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x45617de1eed801d7b051890075ec102243ac17771228003a9d9764000163400056177952b0a000ea751b60075ec1
noncomputable def c1336tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1776237413773) c1336tll c1336tlr
noncomputable def c1336trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc4ba000e55808c0eb092e0011585e4fb6ce8003956000a00018399dc000092ec4bb585f784ac28000382c48a0000e0a5dc000092e
noncomputable def c1336trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4560bc4bee2401d605f6ce800bc4bc4ba002f12c056007581767763ac197a5dd8eb065e00010bbd00d1890075817
noncomputable def c1336tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37999019614) c1336trl c1336trr
noncomputable def c1336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3766373940705) c1336tl c1336tr
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x561700ea3ac00018000), (unpackWindows 18 3 5 0x312eed9d9776ceec08dcbb867700463b892312eed88db00560008c48a56140028000), c1336t⟩
theorem c1336tll_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336tll.values = true := by
  decide +kernel
theorem c1336tlr_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336tlr.values = true := by
  decide +kernel
theorem c1336tl_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1776237413773) c1336tll c1336tlr (by decide +kernel) c1336tll_closed c1336tlr_closed
theorem c1336trl_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336trl.values = true := by
  decide +kernel
theorem c1336trr_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336trr.values = true := by
  decide +kernel
theorem c1336tr_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37999019614) c1336trl c1336trr (by decide +kernel) c1336trl_closed c1336trr_closed
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3766373940705) c1336tl c1336tr (by decide +kernel) c1336tl_closed c1336tr_closed
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 7944317217
noncomputable def c1337tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xfb3e0053ba0acf8ef0cb0fb3e3bc32c0acf8014ee800010cd3a8000053b4ea000000000601853800018067ce00006000028ef0cb0
noncomputable def c1337tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x67e40001634000000328100019a74a04000769d2812b3f4ed3ba3ecfd3b4ee82b3f0cd3ba3ecfc334ee8000b4ed3ba00560000281
noncomputable def c1337tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741560040) c1337tlll c1337tllr
noncomputable def c1337tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1580a77f459f60000fd101597867f459f65e19fd12b3e000ee77ecf8003b9d00019a75e54000769d7952b0a000ee759f60077fc1
noncomputable def c1337tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x56669d7fd67d97865ff4056029d7fd67d80a75ff59f6769dfd101599a77f459f6669dfd10159da77f440565e197fd
noncomputable def c1337tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1784024784849) c1337tlrl c1337tlrr
noncomputable def c1337tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98670485) c1337tll c1337tlr
noncomputable def c1337trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xfb3e00519d8acf8ef0666fb3e3bc1998acf8014676fb3e0000e08002800060e0159da75ff59f6769d7fd2b0a0000e0becf800395e
noncomputable def c1337trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb0cbf4cc00053af403015801de05d9fd0000a2f2b3f4ed19dbecfd3b46762b3f0cd19dbecfc334676000b4ed19d8000432f403
noncomputable def c1337trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741557878) c1337trll c1337trlr
noncomputable def c1337trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x67f40a768fd9fd5e19a3f00100a768fc05d029da3ffb3f4ebf4cc0045e19a3ffb3f0cbf4cc002d3afd332b3f4ebf4cc05d5e19a3f
noncomputable def c1337trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19f6007787f2b3e002f52fecf800bd4b015801de1fc05d769da3f01759a768fd9fd669da3f0011da768fd9fd769da3f
noncomputable def c1337trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1181342271) c1337trrl c1337trrr
noncomputable def c1337tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 742965574963) c1337trl c1337trr
noncomputable def c1337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1784129640445) c1337tl c1337tr
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1da7734e829dbc3201de9da433400283bc00018000), (unpackWindows 7 3 5 0x1f67cacfb3ec015856140028000), c1337t⟩
theorem c1337tlll_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337tlll.values = true := by
  decide +kernel
theorem c1337tllr_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337tllr.values = true := by
  decide +kernel
theorem c1337tll_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741560040) c1337tlll c1337tllr (by decide +kernel) c1337tlll_closed c1337tllr_closed
theorem c1337tlrl_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337tlrl.values = true := by
  decide +kernel
theorem c1337tlrr_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337tlrr.values = true := by
  decide +kernel
theorem c1337tlr_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1784024784849) c1337tlrl c1337tlrr (by decide +kernel) c1337tlrl_closed c1337tlrr_closed
theorem c1337tl_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98670485) c1337tll c1337tlr (by decide +kernel) c1337tll_closed c1337tlr_closed
theorem c1337trll_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337trll.values = true := by
  decide +kernel
theorem c1337trlr_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337trlr.values = true := by
  decide +kernel
theorem c1337trl_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741557878) c1337trll c1337trlr (by decide +kernel) c1337trll_closed c1337trlr_closed
theorem c1337trrl_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337trrl.values = true := by
  decide +kernel
theorem c1337trrr_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337trrr.values = true := by
  decide +kernel
theorem c1337trr_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1181342271) c1337trrl c1337trrr (by decide +kernel) c1337trrl_closed c1337trrr_closed
theorem c1337tr_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 742965574963) c1337trl c1337trr (by decide +kernel) c1337trl_closed c1337trr_closed
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 2) c1337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1784129640445) c1337tl c1337tr (by decide +kernel) c1337tl_closed c1337tr_closed
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 8200317217
noncomputable def c1338tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a8a000e27405500002810000000ca0400045d3695000edac6a80003c6b1aa0000000006014538000180000ee9b6a800028e2e9a8
noncomputable def c1338tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5500717170000e9b500c00036b140300011ac500c0005628382000158d6274aa28000382000136a0e08002800050e
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81483933) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b1acdb58ba71ac5b5880711c5ce9b40018000), (unpackWindows 4 3 5 0x15455140028000), c1338t⟩
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tl.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tr.values = true := by
  decide +kernel
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81483933) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 8264317217
noncomputable def c1339t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe9b500c05500717170000d42100c002800050e0000842100c0004da84032a8a000e27400000032810001174da540028e2e9a800000000601453800018001540000a04aa28000382
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x45d300e238b9d36cda86a1084200018000), (unpackWindows 4 3 5 0x15455140028000), c1339t⟩
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 2) c1339t.values = true := by
  decide +kernel
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1340M : Machine 4 := unpackMachine4 8520317217
noncomputable def c1340tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x67f23ac2f20002df70bb002723ac2f200005f7c180000000006018538000180914e00006000028eb0bb0
noncomputable def c1340tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x97e4000163400000032810001be0ca04056000028102737dc2f219fcdf70bc897f37dc2f23f990000281
noncomputable def c1340tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2610415995848) c1340tlll c1340tllr
noncomputable def c1340tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2643ac177539942fbfc1fe650beff053990075fc10001b85de54ac28003a9dcc8a000ea77f990075fc1
noncomputable def c1340tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x13b85f794acfd617de5ccbf585f7965f95f705dd97e43ac17740995f705dd67e57dc1774004d617de5
noncomputable def c1340tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1784842749405) c1340tlrl c1340tlrr
noncomputable def c1340tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90273685) c1340tll c1340tlr
noncomputable def c1340trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2723ac24b8002df7c60e97f200024bb3228000382ccbfb85f79405642fbff12b0a0000e08002800060e
noncomputable def c1340trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2b3f585e5b8004ee1793eccbe000e55a5fcdf7092e97f23ac24b809cdf7092e67f37dc24b8004d61793e
noncomputable def c1340trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1785782274350) c1340trll c1340trlr
noncomputable def c1340trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xccbe002f32ff99007581700010bef89c05600758172b3fb85e5bb32fee1796e00010bbd20d3990075817
noncomputable def c1340trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfe650bee1fc05642fb87f4e650bee1fcacfee0bccb2b3f582f32f32fd60bccb0013b82f32f32fee0bccb
noncomputable def c1340trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1298185419) c1340trrl c1340trrr
noncomputable def c1340tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3517534271854) c1340trl c1340trr
noncomputable def c1340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 743010565605) c1340tl c1340tr
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5f7c85f7b85eb0b8075bee03ac00018000), (unpackWindows 13 3 5 0x665f2b3f2fe59fc8139fe649cc80560009cc8a56140028000), c1340t⟩
theorem c1340tlll_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tlll.values = true := by
  decide +kernel
theorem c1340tllr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tllr.values = true := by
  decide +kernel
theorem c1340tll_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2610415995848) c1340tlll c1340tllr (by decide +kernel) c1340tlll_closed c1340tllr_closed
theorem c1340tlrl_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tlrl.values = true := by
  decide +kernel
theorem c1340tlrr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tlrr.values = true := by
  decide +kernel
theorem c1340tlr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1784842749405) c1340tlrl c1340tlrr (by decide +kernel) c1340tlrl_closed c1340tlrr_closed
theorem c1340tl_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90273685) c1340tll c1340tlr (by decide +kernel) c1340tll_closed c1340tlr_closed
theorem c1340trll_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340trll.values = true := by
  decide +kernel
theorem c1340trlr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340trlr.values = true := by
  decide +kernel
theorem c1340trl_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1785782274350) c1340trll c1340trlr (by decide +kernel) c1340trll_closed c1340trlr_closed
theorem c1340trrl_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340trrl.values = true := by
  decide +kernel
theorem c1340trrr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340trrr.values = true := by
  decide +kernel
theorem c1340trr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1298185419) c1340trrl c1340trrr (by decide +kernel) c1340trrl_closed c1340trrr_closed
theorem c1340tr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3517534271854) c1340trl c1340trr (by decide +kernel) c1340trl_closed c1340trr_closed
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 743010565605) c1340tl c1340tr (by decide +kernel) c1340tl_closed c1340tr_closed
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 8776317217
noncomputable def c1341tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc400f1033c4c3f10fcc33f30000c0f03003cc0c031
noncomputable def c1341tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff4ccfd00ff4c3fd0c3f730fd300f4cf3d303f40cfd
noncomputable def c1341tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c1341tll c1341tlr
noncomputable def c1341trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cf33ce0ff3b3fcecc33b3ccecc0c8300e0fc3833ce
noncomputable def c1341trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f3c3ff3cffcc03cf0cfcf33f30f3cf3cf300fcc0ff3
noncomputable def c1341tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c1341trl c1341trr
noncomputable def c1341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1341tl c1341tr
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1341t⟩
theorem c1341tll_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tll.values = true := by
  decide +kernel
theorem c1341tlr_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tlr.values = true := by
  decide +kernel
theorem c1341tl_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c1341tll c1341tlr (by decide +kernel) c1341tll_closed c1341tlr_closed
theorem c1341trl_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341trl.values = true := by
  decide +kernel
theorem c1341trr_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341trr.values = true := by
  decide +kernel
theorem c1341tr_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c1341trl c1341trr (by decide +kernel) c1341trl_closed c1341trr_closed
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1341tl c1341tr (by decide +kernel) c1341tl_closed c1341tr_closed
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 8904317217
noncomputable def c1342tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc400f1033c4c3f10fcc33f30000c0f03003cc0c031
noncomputable def c1342tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33032333f4c3fd33ff730fd33cf4c0fd0c3f40cfd
noncomputable def c1342tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1342tll c1342tlr
noncomputable def c1342trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf30c3cf30f30f3cf33ce0fc3b30cecf33b3fce
noncomputable def c1342trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf00f3cc3cf03f3c3ff30cfcf33f303fcf3ff3
noncomputable def c1342tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c1342trl c1342trr
noncomputable def c1342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1342tl c1342tr
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1342t⟩
theorem c1342tll_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tll.values = true := by
  decide +kernel
theorem c1342tlr_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tlr.values = true := by
  decide +kernel
theorem c1342tl_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1342tll c1342tlr (by decide +kernel) c1342tll_closed c1342tlr_closed
theorem c1342trl_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342trl.values = true := by
  decide +kernel
theorem c1342trr_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342trr.values = true := by
  decide +kernel
theorem c1342tr_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c1342trl c1342trr (by decide +kernel) c1342trl_closed c1342trr_closed
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1342tl c1342tr (by decide +kernel) c1342tl_closed c1342tr_closed
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 8968317237
noncomputable def c1343tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff31003c73f3103cc43f313fcc4f0ccfc330f030000c30030f0030c031
noncomputable def c1343tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3fc3cf0c03b300e00f3c33f23cfcb30fdf03c430fdcc0cbf3f2
noncomputable def c1343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c1343tl c1343tr
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1343t⟩
theorem c1343tl_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tl.values = true := by
  decide +kernel
theorem c1343tr_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tr.values = true := by
  decide +kernel
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c1343tl c1343tr (by decide +kernel) c1343tl_closed c1343tr_closed
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 8968317277
noncomputable def c1344tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf13fcc7ff310fcc4cf31f3cc73f3103cc70031300c4f0cc000c0f030fc3330f31
noncomputable def c1344tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3fc3cf00f3fc00e0c03b03cf3cfc833f2ccfc830320c3f730fdcc0cbf3f2
noncomputable def c1344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1344tl c1344tr
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1344t⟩
theorem c1344tl_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tl.values = true := by
  decide +kernel
theorem c1344tr_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tr.values = true := by
  decide +kernel
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1344tl c1344tr (by decide +kernel) c1344tl_closed c1344tr_closed
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 8968317337
noncomputable def c1345tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3281017745d2dd00540000281000aba5a1b0bbeae8ba64000a3a5a1b005d8074b742efa000e9910d780745d8435f45d17600005a1018000000000601053800018000014b42050bbe8e8ba64
noncomputable def c1345tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x545179937017745e7b2805400799172a1aba59f08002da1040e2a1a3a59f0805d8079eca2a0a0000e08a86ae8bcbd01514b41b04002af32da12a0a000f2740028f32da12a1a3a2f2f4002800040e
noncomputable def c1345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69218945) c1345tl c1345tr
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa2f201e574b0e96a2e801d29685a105d163a2c0018000), (unpackWindows 6 3 5 0x5d950d015054140028000), c1345t⟩
theorem c1345tl_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345tl.values = true := by
  decide +kernel
theorem c1345tr_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345tr.values = true := by
  decide +kernel
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69218945) c1345tl c1345tr (by decide +kernel) c1345tl_closed c1345tr_closed
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 8968317377
noncomputable def c1346tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03c430fd003c4ff31ffcc4c0f10fcc4c03103cc4f0cc000c0f030fc3333f31
noncomputable def c1346tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cff0f3ff30eccc38f30e00f3c300ecc038f3f2cc0c833f2fcfc8330e
noncomputable def c1346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c1346tl c1346tr
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1346t⟩
theorem c1346tl_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tl.values = true := by
  decide +kernel
theorem c1346tr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tr.values = true := by
  decide +kernel
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c1346tl c1346tr (by decide +kernel) c1346tl_closed c1346tr_closed
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 8968317477
noncomputable def c1347tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff31ffcc40f310fcc73f31fc3f0c031000c0f0303c3f3c031
noncomputable def c1347tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cff0f3c300efc03803cf0cfc8f3f20c3f730fdcc0cbf3f2
noncomputable def c1347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1347tl c1347tr
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1347t⟩
theorem c1347tl_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tl.values = true := by
  decide +kernel
theorem c1347tr_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tr.values = true := by
  decide +kernel
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1347tl c1347tr (by decide +kernel) c1347tl_closed c1347tr_closed
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 10376317217
noncomputable def c1348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd03c70f103f4ff0ffc0cf000c3c30f3c3031
noncomputable def c1348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf0f0f3c33f0f3323cc8c32cff4ffd0cc8c0e
noncomputable def c1348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1348tl c1348tr
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1348t⟩
theorem c1348tl_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tl.values = true := by
  decide +kernel
theorem c1348tr_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tr.values = true := by
  decide +kernel
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1348tl c1348tr (by decide +kernel) c1348tl_closed c1348tr_closed
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 10440317217
noncomputable def c1349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff43fdcff40fdc3c403d33f7031ffc0031f3c0030f0c0cf03fc00f1
noncomputable def c1349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3cfc30f3c3c3030f0c3cf0c3ce033b0ce0038332ccc8f32303b3ce
noncomputable def c1349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1349tl c1349tr
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1349t⟩
theorem c1349tl_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tl.values = true := by
  decide +kernel
theorem c1349tr_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tr.values = true := by
  decide +kernel
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1349tl c1349tr (by decide +kernel) c1349tl_closed c1349tr_closed
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 10504317217
noncomputable def c1350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fd03c70f133f4ff0ffc0cf000c3c30f3c3031
noncomputable def c1350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf3f0c0cfc33cc0e0f0f33230c83323ccb3c3
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1350t⟩
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tl.values = true := by
  decide +kernel
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tr.values = true := by
  decide +kernel
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 10760317217
noncomputable def c1351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fd33f43fdc0f70f10fc70fdc0c4ff0ffc0cf000c3c30f3c00f1
noncomputable def c1351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cf3f0c3cf0f0cfce330f3c3cc38c0e0c3b33230c83323cc8cce
noncomputable def c1351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1351tl c1351tr
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1351t⟩
theorem c1351tl_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351tl.values = true := by
  decide +kernel
theorem c1351tr_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351tr.values = true := by
  decide +kernel
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1351tl c1351tr (by decide +kernel) c1351tl_closed c1351tr_closed
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 10824317217
noncomputable def c1352tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28df37c50000000ca04aa2800379d000137cde74003be6f9b0000000006014538000180016201be6c00550000281
noncomputable def c1352tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3e6f617000137a100c0003e6f403015401bd85c0002108403000137b0e08002800050e000a37b22a80003d08403
noncomputable def c1352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815529858) c1352tl c1352tr
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4df31be6f9bc037cde87a1084200018000), (unpackWindows 4 3 5 0x15455140028000), c1352t⟩
theorem c1352tl_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352tl.values = true := by
  decide +kernel
theorem c1352tr_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352tr.values = true := by
  decide +kernel
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815529858) c1352tl c1352tr (by decide +kernel) c1352tl_closed c1352tr_closed
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 11016317217
noncomputable def c1353tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ffc303103c7cf000c3c3033c0ff0
noncomputable def c1353tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdc0f7c3dc3f7cfd
noncomputable def c1353tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1353tll c1353tlr
noncomputable def c1353trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333830ecc38f3230c8332ccc8c0e
noncomputable def c1353trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3cff333cc3f3cfccccf
noncomputable def c1353tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1353trl c1353trr
noncomputable def c1353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1353tl c1353tr
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1353t⟩
theorem c1353tll_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tll.values = true := by
  decide +kernel
theorem c1353tlr_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tlr.values = true := by
  decide +kernel
theorem c1353tl_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1353tll c1353tlr (by decide +kernel) c1353tll_closed c1353tlr_closed
theorem c1353trl_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353trl.values = true := by
  decide +kernel
theorem c1353trr_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353trr.values = true := by
  decide +kernel
theorem c1353tr_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1353trl c1353trr (by decide +kernel) c1353trl_closed c1353trr_closed
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1353tl c1353tr (by decide +kernel) c1353tl_closed c1353tr_closed
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 11080317217
noncomputable def c1354tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc703103c70f1f3c0ff000c3c3033c3ff0
noncomputable def c1354tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccbffd30c83320ff73fdc3f4cfdf3f4ffd
noncomputable def c1354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1354tll c1354tlr
noncomputable def c1354trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3bf0e333bcce0c3b30efcc8c0ef038f0e
noncomputable def c1354trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfcfccff333cfcf30fcfff3
noncomputable def c1354tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1354trl c1354trr
noncomputable def c1354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1354tl c1354tr
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1354t⟩
theorem c1354tll_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tll.values = true := by
  decide +kernel
theorem c1354tlr_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tlr.values = true := by
  decide +kernel
theorem c1354tl_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1354tll c1354tlr (by decide +kernel) c1354tll_closed c1354tlr_closed
theorem c1354trl_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354trl.values = true := by
  decide +kernel
theorem c1354trr_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354trr.values = true := by
  decide +kernel
theorem c1354tr_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1354trl c1354trr (by decide +kernel) c1354trl_closed c1354trr_closed
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1354tl c1354tr (by decide +kernel) c1354tl_closed c1354tr_closed
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 11144317217
noncomputable def c1355tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ffc303103c7cf000c3c3033c0ff0
noncomputable def c1355tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332cff4ffd30c8cfdcfc703dc3f43fd
noncomputable def c1355tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1355tll c1355tlr
noncomputable def c1355trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33338fce33cf30e3cc8c0e0c38f0e
noncomputable def c1355trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf3fcfc0f333c3cf
noncomputable def c1355tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c1355trl c1355trr
noncomputable def c1355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1355tl c1355tr
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1355t⟩
theorem c1355tll_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tll.values = true := by
  decide +kernel
theorem c1355tlr_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tlr.values = true := by
  decide +kernel
theorem c1355tl_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1355tll c1355tlr (by decide +kernel) c1355tll_closed c1355tlr_closed
theorem c1355trl_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355trl.values = true := by
  decide +kernel
theorem c1355trr_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355trr.values = true := by
  decide +kernel
theorem c1355tr_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c1355trl c1355trr (by decide +kernel) c1355trl_closed c1355trr_closed
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1355tl c1355tr (by decide +kernel) c1355tl_closed c1355tr_closed
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 11336317217
noncomputable def c1356tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc703103c70f1f3c0ff000c3c3033c3ff0
noncomputable def c1356tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb3fd3ff7ffd33f7cfdffc703dc3f43fd
noncomputable def c1356tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1356tll c1356tlr
noncomputable def c1356trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce3f38f0efc38cce303830eccc8f32fccb30e
noncomputable def c1356trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfcfccff333cfcf30fcfff3
noncomputable def c1356tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1356trl c1356trr
noncomputable def c1356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1356tl c1356tr
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1356t⟩
theorem c1356tll_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tll.values = true := by
  decide +kernel
theorem c1356tlr_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tlr.values = true := by
  decide +kernel
theorem c1356tl_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1356tll c1356tlr (by decide +kernel) c1356tll_closed c1356tlr_closed
theorem c1356trl_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356trl.values = true := by
  decide +kernel
theorem c1356trr_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356trr.values = true := by
  decide +kernel
theorem c1356tr_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1356trl c1356trr (by decide +kernel) c1356trl_closed c1356trr_closed
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1356tl c1356tr (by decide +kernel) c1356tl_closed c1356tr_closed
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 11464317217
noncomputable def c1357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd0ff703103c70f1f3c0ff000c3c3033c3ff0
noncomputable def c1357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3c3f3cfccff3ccc8f323ff4c320cc8c0e
noncomputable def c1357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1357tl c1357tr
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1357t⟩
theorem c1357tl_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tl.values = true := by
  decide +kernel
theorem c1357tr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tr.values = true := by
  decide +kernel
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1357tl c1357tr (by decide +kernel) c1357tl_closed c1357tr_closed
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 11656317217
noncomputable def c1358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdcff73f1c0f70fd03c70f100c3c30c0c43f1
noncomputable def c1358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3ccc33f0c3cf0c0f3033038cce3f38f03
noncomputable def c1358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1358tl c1358tr
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1358t⟩
theorem c1358tl_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tl.values = true := by
  decide +kernel
theorem c1358tr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tr.values = true := by
  decide +kernel
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1358tl c1358tr (by decide +kernel) c1358tl_closed c1358tr_closed
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 12616317217
noncomputable def c1359tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cf40ff133fc4c03d003c40cf1000c0f030300c4c3f1
noncomputable def c1359tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0380ffd33ff73032333f403fd0c3f730fd033f4c3fd
noncomputable def c1359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1359tll c1359tlr
noncomputable def c1359trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cc0f330fccf3f33ccf383fcecc33b3cce0cf3b3fce
noncomputable def c1359trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f3c3ff3cffcc03cf0cfcf33f30f3cf3cf300fcc0ff3
noncomputable def c1359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c1359trl c1359trr
noncomputable def c1359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c1359tl c1359tr
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1359t⟩
theorem c1359tll_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359tll.values = true := by
  decide +kernel
theorem c1359tlr_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359tlr.values = true := by
  decide +kernel
theorem c1359tl_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1359tll c1359tlr (by decide +kernel) c1359tll_closed c1359tlr_closed
theorem c1359trl_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359trl.values = true := by
  decide +kernel
theorem c1359trr_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359trr.values = true := by
  decide +kernel
theorem c1359tr_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c1359trl c1359trr (by decide +kernel) c1359trl_closed c1359trr_closed
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c1359tl c1359tr (by decide +kernel) c1359tl_closed c1359tr_closed
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 14088317237
noncomputable def c1360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff33f4c32303b03103c700c00c3c3033330f1
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1360t⟩
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360t.values = true := by
  decide +kernel
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 14088317277
noncomputable def c1361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcfff00e33f4c32303b03103c4ccc00c3c3000c70f1
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1361t⟩
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361t.values = true := by
  decide +kernel
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 14088317377
noncomputable def c1362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc30e30c8c0ecc380f1c3c4ccc00c3c30c0c4cfd
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1362t⟩
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  decide +kernel
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 14088317437
noncomputable def c1363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3ffcc0ef3f4c320fff0f1c0c40f133f0030f0c3c3cf3f0cfd
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1363t⟩
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  decide +kernel
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 14088317457
noncomputable def c1364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7c3103c70f133f3cfc00c3c30f0f3031
noncomputable def c1364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfff3038cfff3f4c32f0cbcff
noncomputable def c1364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1364tl c1364tr
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1364t⟩
theorem c1364tl_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tl.values = true := by
  decide +kernel
theorem c1364tr_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tr.values = true := by
  decide +kernel
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1364tl c1364tr (by decide +kernel) c1364tl_closed c1364tr_closed
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 14088317477
noncomputable def c1365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffc0e30c8c0e0ffccfd03c70f1f3f0030f0c0cfcc0c7cfd
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1365t⟩
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  decide +kernel
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 14088317497
noncomputable def c1366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffc3f30c8c0e0ffccfd03c70f1f3f0030f0c0cfcc0c7cfd
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1366t⟩
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366t.values = true := by
  decide +kernel
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 14088317597
noncomputable def c1367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffccfd30c8c0ec0c40f100c3c3033f30f1
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1367t⟩
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  decide +kernel
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 15368317217
noncomputable def c1368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcc3230383ff03c70f100c3c30c0c4cfd
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1368t⟩
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  decide +kernel
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 16776317217
noncomputable def c1369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffccce30c8c0e330f0f1c0f703100c3c3003c4cfd
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1369t⟩
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  decide +kernel
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 16840317217
noncomputable def c1370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ff330c3ff3038c32c038ccec0f40f1c3c403100c3c30c0c4cfd
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1370t⟩
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  decide +kernel
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 16904317217
noncomputable def c1371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff330cc0e333b03f33f70f1c0f703100c3c3003c4c32
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1371t⟩
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  decide +kernel
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 17160317217
noncomputable def c1372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ff330c3ffcc38c0e0c38cce33f70f1c0f703100c3c3003c4c32
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1372t⟩
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  decide +kernel
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 17416317217
noncomputable def c1373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32303bc3d33f7cfd03c70f100c3c30c0c703d
noncomputable def c1373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff3cccff333bcce33cfcff
noncomputable def c1373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1373tl c1373tr
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1373t⟩
theorem c1373tl_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373tl.values = true := by
  decide +kernel
theorem c1373tr_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373tr.values = true := by
  decide +kernel
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1373tl c1373tr (by decide +kernel) c1373tl_closed c1373tr_closed
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 17480317217
noncomputable def c1374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c0f4cfdf3f40f100c3c30c0c70f1
noncomputable def c1374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccf3f038ccef33bcf3
noncomputable def c1374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1374tl c1374tr
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1374t⟩
theorem c1374tl_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tl.values = true := by
  decide +kernel
theorem c1374tr_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tr.values = true := by
  decide +kernel
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1374tl c1374tr (by decide +kernel) c1374tl_closed c1374tr_closed
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 17544317217
noncomputable def c1375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8cfdf3f4c3203c70f100c3c30c0c703d
noncomputable def c1375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fffcf3333bcce33cfc3f
noncomputable def c1375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1375tl c1375tr
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1375t⟩
theorem c1375tl_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tl.values = true := by
  decide +kernel
theorem c1375tr_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tr.values = true := by
  decide +kernel
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1375tl c1375tr (by decide +kernel) c1375tl_closed c1375tr_closed
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 17736317217
noncomputable def c1376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff43fdcff4cfdc0f70fdf3f4ff10fc73f103c4030f0c3031c3c7ff1
noncomputable def c1376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffff3cfccff30fffcf3ff38cf3f338c323038cce3f383f3
noncomputable def c1376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1376tl c1376tr
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1376t⟩
theorem c1376tl_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tl.values = true := by
  decide +kernel
theorem c1376tr_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tr.values = true := by
  decide +kernel
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1376tl c1376tr (by decide +kernel) c1376tl_closed c1376tr_closed
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 17864317217
noncomputable def c1377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffccce30c8c0e33cf0f1c0f703100c3c3003c4cfd
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1377t⟩
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  decide +kernel
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 17992317217
noncomputable def c1378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4cf1f3c4cfdc0c40f100c3030f0c30f1
noncomputable def c1378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff0fccff303bc0ef00fcff
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1378t⟩
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tl.values = true := by
  decide +kernel
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tr.values = true := by
  decide +kernel
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 18056317217
noncomputable def c1379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8cfdf3f40f100c3c30c0c70f1
noncomputable def c1379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff00fc3f33fc3ff
noncomputable def c1379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1379tl c1379tr
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1379t⟩
theorem c1379tl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tl.values = true := by
  decide +kernel
theorem c1379tr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tr.values = true := by
  decide +kernel
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1379tl c1379tr (by decide +kernel) c1379tl_closed c1379tr_closed
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 18120317217
noncomputable def c1380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3038c32003bcfdc3f4cfdc0c803d03c70f100c403030c3c30c0c40fd
noncomputable def c1380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ffc3f33fc3ff3f0c3c3cf0c0c3c33bc03c30ffc3
noncomputable def c1380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1380tl c1380tr
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1380t⟩
theorem c1380tl_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tl.values = true := by
  decide +kernel
theorem c1380tr_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tr.values = true := by
  decide +kernel
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1380tl c1380tr (by decide +kernel) c1380tl_closed c1380tr_closed
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 18376317217
noncomputable def c1381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32303bc3d33f7cfd03c70f100c3c30c0c4c3d
noncomputable def c1381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff30ffc3f03ffcff
noncomputable def c1381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c1381tl c1381tr
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1381t⟩
theorem c1381tl_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tl.values = true := by
  decide +kernel
theorem c1381tr_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tr.values = true := by
  decide +kernel
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c1381tl c1381tr (by decide +kernel) c1381tl_closed c1381tr_closed
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 18440317217
noncomputable def c1382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e33f7cfd30c80f100c3c30c0c70f1
noncomputable def c1382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff00fc3f33fc3ff
noncomputable def c1382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1382tl c1382tr
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1382t⟩
theorem c1382tl_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tl.values = true := by
  decide +kernel
theorem c1382tr_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tr.values = true := by
  decide +kernel
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1382tl c1382tr (by decide +kernel) c1382tl_closed c1382tr_closed
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 18632317217
noncomputable def c1383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8cfdf3f40f100c3c30c0c70f1
noncomputable def c1383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff0cfc3f33fc3ff
noncomputable def c1383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1383tl c1383tr
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1383t⟩
theorem c1383tl_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tl.values = true := by
  decide +kernel
theorem c1383tr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tr.values = true := by
  decide +kernel
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1383tl c1383tr (by decide +kernel) c1383tl_closed c1383tr_closed
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 18696317217
noncomputable def c1384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4cfdf3f7c3100c3c30c0c40f1
noncomputable def c1384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff303bc33f0ffcff
noncomputable def c1384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1384tl c1384tr
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1384t⟩
theorem c1384tl_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tl.values = true := by
  decide +kernel
theorem c1384tr_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tr.values = true := by
  decide +kernel
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1384tl c1384tr (by decide +kernel) c1384tl_closed c1384tr_closed
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 18760317217
noncomputable def c1385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd30c80f100c3c30c0c70f1
noncomputable def c1385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff0cfc3f33fc3ff
noncomputable def c1385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1385tl c1385tr
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1385t⟩
theorem c1385tl_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tl.values = true := by
  decide +kernel
theorem c1385tr_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tr.values = true := by
  decide +kernel
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1385tl c1385tr (by decide +kernel) c1385tl_closed c1385tr_closed
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 19016317217
noncomputable def c1386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8cfdf3f40f100c3c30c0c70f1
noncomputable def c1386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff0cfc3f33fc3ff
noncomputable def c1386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1386tl c1386tr
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1386t⟩
theorem c1386tl_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tl.values = true := by
  decide +kernel
theorem c1386tr_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tr.values = true := by
  decide +kernel
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1386tl c1386tr (by decide +kernel) c1386tl_closed c1386tr_closed
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 20616317217
noncomputable def c1387tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd30ff430fd03fc4c0fdcc3f73ff0300c40ff0000c0f0300ffc000f1
noncomputable def c1387tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcc3ff03f0c3fc3cff0c3fce0cf0c300e33ff730320cf3b33c3
noncomputable def c1387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1387tl c1387tr
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1387t⟩
theorem c1387tl_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387tl.values = true := by
  decide +kernel
theorem c1387tr_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387tr.values = true := by
  decide +kernel
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1387tl c1387tr (by decide +kernel) c1387tl_closed c1387tr_closed
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 20680317217
noncomputable def c1388tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5e397952b0a000ee74000000328101580000a075aa0000281d6a800016351ad0ef1cd0d6b43bc73428538000180000000006018538000180000a3bc72c3bad0ef1cd0
noncomputable def c1388tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2b0a0000e0b5428000382d6b578e7ba7bad5e39ee9d77578e7ba408a0ef15e5023578e7ba75aa00039ddd75801dff151aa0077fc5eea8000e7751ad5e39ee9
noncomputable def c1388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3659983240093) c1388tll c1388tlr
noncomputable def c1388trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x11cbd00c0560077897eeba3bc59991ad0077a7ed77401de9fbbad0003a4e46ba3bc59980045e39a3ed6b400028b808d0ef1a2ed6b4000e93b5ae8ef1666
noncomputable def c1388trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd77401cf54c08d0effd5346b401cf54f5ad0073d53eeb401cf54f5ad000bd53eeb4002f54fbae8effd3346ba3bff4cf5ae8effd3346b4002f54c0045e2bd53
noncomputable def c1388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3687766784151) c1388trl c1388trr
noncomputable def c1388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090190) c1388tl c1388tr
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x5e3900ee3bc40018000), (unpackWindows 15 3 5 0x1dd775aea35dd775dd6b5ad235a0235ad500560008d50a56140028000), c1388t⟩
theorem c1388tll_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tll.values = true := by
  decide +kernel
theorem c1388tlr_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tlr.values = true := by
  decide +kernel
theorem c1388tl_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3659983240093) c1388tll c1388tlr (by decide +kernel) c1388tll_closed c1388tlr_closed
theorem c1388trl_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388trl.values = true := by
  decide +kernel
theorem c1388trr_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388trr.values = true := by
  decide +kernel
theorem c1388tr_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3687766784151) c1388trl c1388trr (by decide +kernel) c1388trl_closed c1388trr_closed
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090190) c1388tl c1388tr (by decide +kernel) c1388tl_closed c1388tr_closed
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 20744317217
noncomputable def c1389tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffdcc3f4c3fd303f400f103fc430fdcffc00ff00ffc033f0000c0f030ccfc0c031
noncomputable def c1389tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff00fff3fc3303fcc3ff03f0c33c3ccf0c33cecc0c8300e0ff383fc3
noncomputable def c1389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1389tl c1389tr
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1389t⟩
theorem c1389tl_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tl.values = true := by
  decide +kernel
theorem c1389tr_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tr.values = true := by
  decide +kernel
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1389tl c1389tr (by decide +kernel) c1389tl_closed c1389tr_closed
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 21000317217
noncomputable def c1390tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff003fc30ff033fc333f0000c0f0300cfc0f3f0
noncomputable def c1390tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc703f130fc700f13ffc0c031003c403f1
noncomputable def c1390tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c1390tlll c1390tllr
noncomputable def c1390tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fdf03f430fdcc3f4c03d33fc43ff1cffc4c0fd
noncomputable def c1390tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccb3ffdcc0cbcffd03ff70ffd33ff43ffd
noncomputable def c1390tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c1390tlrl c1390tlrr
noncomputable def c1390tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200689) c1390tll c1390tlr
noncomputable def c1390trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f0ec0c38c30e03c38300e33cc83f32cfcc8030e
noncomputable def c1390trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3b33ce3cf3b30ce0fc3b3f0e0c33833ce
noncomputable def c1390trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c1390trll c1390trlr
noncomputable def c1390trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfc33cf0c0fc3c3f0c33c33ff3830c3cc30f33c3
noncomputable def c1390trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffc0fffc3fff03ffcff0cffc300ffcc3ff
noncomputable def c1390trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16323) c1390trrl c1390trrr
noncomputable def c1390tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c1390trl c1390trr
noncomputable def c1390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200498) c1390tl c1390tr
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1390t⟩
theorem c1390tlll_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390tlll.values = true := by
  decide +kernel
theorem c1390tllr_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390tllr.values = true := by
  decide +kernel
theorem c1390tll_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c1390tlll c1390tllr (by decide +kernel) c1390tlll_closed c1390tllr_closed
theorem c1390tlrl_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390tlrl.values = true := by
  decide +kernel
theorem c1390tlrr_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390tlrr.values = true := by
  decide +kernel
theorem c1390tlr_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c1390tlrl c1390tlrr (by decide +kernel) c1390tlrl_closed c1390tlrr_closed
theorem c1390tl_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200689) c1390tll c1390tlr (by decide +kernel) c1390tll_closed c1390tlr_closed
theorem c1390trll_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390trll.values = true := by
  decide +kernel
theorem c1390trlr_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390trlr.values = true := by
  decide +kernel
theorem c1390trl_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c1390trll c1390trlr (by decide +kernel) c1390trll_closed c1390trlr_closed
theorem c1390trrl_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390trrl.values = true := by
  decide +kernel
theorem c1390trrr_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390trrr.values = true := by
  decide +kernel
theorem c1390trr_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16323) c1390trrl c1390trrr (by decide +kernel) c1390trrl_closed c1390trrr_closed
theorem c1390tr_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c1390trl c1390trr (by decide +kernel) c1390trl_closed c1390trr_closed
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200498) c1390tl c1390tr (by decide +kernel) c1390tl_closed c1390tr_closed
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 21064317217
noncomputable def c1391t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf9b500c05500717970000d42100c002800050e0000842100c0004da84032a8a000e2740000003281000117cda540028e2f9a800000000601453800018001540000a04aa28000382
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x45f300e238bdf36cda86a1084200018000), (unpackWindows 4 3 5 0x15455140028000), c1391t⟩
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391t.values = true := by
  decide +kernel
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 21576317217
noncomputable def c1392tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f4c3fd03fc4c0fd0c3f73ff0300c40ff0000c0f0300ffc000f1
noncomputable def c1392tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcc3ff03fcc3ff3cffcc3fce0cfcc300e33ff730320cf3b33f3
noncomputable def c1392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1392tl c1392tr
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1392t⟩
theorem c1392tl_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392tl.values = true := by
  decide +kernel
theorem c1392tr_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392tr.values = true := by
  decide +kernel
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1392tl c1392tr (by decide +kernel) c1392tl_closed c1392tr_closed
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 21704317217
noncomputable def c1393tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3fd03ff430fd03fc4c0fdcc3f73ff0300c40ff0000c0f0300ffc000f1
noncomputable def c1393tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff33ffc03ff0ffcf3ff330ffc33f3ccfcc33cecc0c8300e0ff380ff3
noncomputable def c1393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1393tl c1393tr
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1393t⟩
theorem c1393tl_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393tl.values = true := by
  decide +kernel
theorem c1393tr_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393tr.values = true := by
  decide +kernel
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1393tl c1393tr (by decide +kernel) c1393tl_closed c1393tr_closed
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 21896317217
noncomputable def c1394tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f100c3c30c0c70f1
noncomputable def c1394tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdc0f40fdc3f7cfd
noncomputable def c1394tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1394tll c1394tlr
noncomputable def c1394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3ffffc3cf0cfc30fffcc3ff38cc3f338c323038cce3f383c3
noncomputable def c1394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1394tl c1394tr
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1394t⟩
theorem c1394tll_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tll.values = true := by
  decide +kernel
theorem c1394tlr_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tlr.values = true := by
  decide +kernel
theorem c1394tl_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1394tll c1394tlr (by decide +kernel) c1394tll_closed c1394tlr_closed
theorem c1394tr_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tr.values = true := by
  decide +kernel
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1394tl c1394tr (by decide +kernel) c1394tl_closed c1394tr_closed
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 21960317217
noncomputable def c1395tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff100f43f1cfc4ff1c0c40f100c3c3000c70f1
noncomputable def c1395tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x38ffdfff4c32f3f43fd03f70fd33f73fd
noncomputable def c1395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1395tll c1395tlr
noncomputable def c1395trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3ce3f3bfce333bcce30380cec3383ce
noncomputable def c1395trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffcf0cfc3330fcc30f0ffc3
noncomputable def c1395tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c1395trl c1395trr
noncomputable def c1395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1395tl c1395tr
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1395t⟩
theorem c1395tll_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tll.values = true := by
  decide +kernel
theorem c1395tlr_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tlr.values = true := by
  decide +kernel
theorem c1395tl_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1395tll c1395tlr (by decide +kernel) c1395tll_closed c1395tlr_closed
theorem c1395trl_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395trl.values = true := by
  decide +kernel
theorem c1395trr_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395trr.values = true := by
  decide +kernel
theorem c1395tr_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c1395trl c1395trr (by decide +kernel) c1395trl_closed c1395trr_closed
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1395tl c1395tr (by decide +kernel) c1395tl_closed c1395tr_closed
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 22024317217
noncomputable def c1396tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f133c7cf10fc40f100c3c30c0c70f1
noncomputable def c1396tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff4cfdffc703dc3f7cfd
noncomputable def c1396tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1396tll c1396tlr
noncomputable def c1396trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff38cc3f30fcce303bc0e3338fce
noncomputable def c1396trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffc0ff3f0ffc3c0ff0ff
noncomputable def c1396tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c1396trl c1396trr
noncomputable def c1396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1396tl c1396tr
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1396t⟩
theorem c1396tll_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tll.values = true := by
  decide +kernel
theorem c1396tlr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tlr.values = true := by
  decide +kernel
theorem c1396tl_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1396tll c1396tlr (by decide +kernel) c1396tll_closed c1396tlr_closed
theorem c1396trl_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396trl.values = true := by
  decide +kernel
theorem c1396trr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396trr.values = true := by
  decide +kernel
theorem c1396tr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c1396trl c1396trr (by decide +kernel) c1396trl_closed c1396trr_closed
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1396tl c1396tr (by decide +kernel) c1396tl_closed c1396tr_closed
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 22280317217
noncomputable def c1397tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc703103c70f1f3c0ff000c3c3033c3ff0
noncomputable def c1397tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb3fd3ff7ffd33f7cfdffc703dc3f43fd
noncomputable def c1397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1397tll c1397tlr
noncomputable def c1397trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce3f38f0efc38cce303830eccc8f32fccb30e
noncomputable def c1397trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffcf0cfc3330fcc30f0ffc3
noncomputable def c1397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1397trl c1397trr
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1397t⟩
theorem c1397tll_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tll.values = true := by
  decide +kernel
theorem c1397tlr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tlr.values = true := by
  decide +kernel
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1397tll c1397tlr (by decide +kernel) c1397tll_closed c1397tlr_closed
theorem c1397trl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397trl.values = true := by
  decide +kernel
theorem c1397trr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397trr.values = true := by
  decide +kernel
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1397trl c1397trr (by decide +kernel) c1397trl_closed c1397trr_closed
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 22344317217
noncomputable def c1398tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa280003822a8a000e6740028e6faa92d70000e334000000328100000000601453800018001540000a0400046cf695
noncomputable def c1398tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16a01c6d8c0550073797000a38d9f5c0003da8403016a01cf0f800021084030000d42100c00059ed403
noncomputable def c1398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1398tl c1398tr
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x71b007300e31b3ecf6bda86a1084200018000), (unpackWindows 5 3 5 0xb5015455140028000), c1398t⟩
theorem c1398tl_closed : every (GhostNGram.checkLocal c1398M c1398S 2) c1398tl.values = true := by
  decide +kernel
theorem c1398tr_closed : every (GhostNGram.checkLocal c1398M c1398S 2) c1398tr.values = true := by
  decide +kernel
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 2) c1398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1398tl c1398tr (by decide +kernel) c1398tl_closed c1398tr_closed
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 22536317217
noncomputable def c1399tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f100c3c30c0c70f1
noncomputable def c1399tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfdf0f70fd33f43fd
noncomputable def c1399tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1399tll c1399tlr
noncomputable def c1399trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccf3f3ccfce3038ccef33bfce
noncomputable def c1399trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff3fcfff333fc3ff
noncomputable def c1399tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c1399trl c1399trr
noncomputable def c1399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1399tl c1399tr
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1399t⟩
theorem c1399tll_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tll.values = true := by
  decide +kernel
theorem c1399tlr_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tlr.values = true := by
  decide +kernel
theorem c1399tl_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1399tll c1399tlr (by decide +kernel) c1399tll_closed c1399tlr_closed
theorem c1399trl_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399trl.values = true := by
  decide +kernel
theorem c1399trr_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399trr.values = true := by
  decide +kernel
theorem c1399tr_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c1399trl c1399trr (by decide +kernel) c1399trl_closed c1399trr_closed
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1399tl c1399tr (by decide +kernel) c1399tl_closed c1399tr_closed
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 22600317217
noncomputable def c1400tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f100c3c30c0c70f1
noncomputable def c1400tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfdc0f70fd33f43fd
noncomputable def c1400tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1400tll c1400tlr
noncomputable def c1400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffff3cfccff30fffcf3ff38cf3f338c0ef038cce3f383f3
noncomputable def c1400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1400tl c1400tr
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1400t⟩
theorem c1400tll_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tll.values = true := by
  decide +kernel
theorem c1400tlr_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tlr.values = true := by
  decide +kernel
theorem c1400tl_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1400tll c1400tlr (by decide +kernel) c1400tll_closed c1400tlr_closed
theorem c1400tr_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tr.values = true := by
  decide +kernel
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1400tl c1400tr (by decide +kernel) c1400tl_closed c1400tr_closed
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 22664317217
noncomputable def c1401tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f100c3c30c0c70f1
noncomputable def c1401tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ffdfff43fdc3f4cfdf3f73fd
noncomputable def c1401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1401tll c1401tlr
noncomputable def c1401trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfcf30fcffce333bcce3f38cf3
noncomputable def c1401trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcffffcfc3f33fc3ff
noncomputable def c1401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1401trl c1401trr
noncomputable def c1401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1401tl c1401tr
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1401t⟩
theorem c1401tll_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tll.values = true := by
  decide +kernel
theorem c1401tlr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tlr.values = true := by
  decide +kernel
theorem c1401tl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1401tll c1401tlr (by decide +kernel) c1401tll_closed c1401tlr_closed
theorem c1401trl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401trl.values = true := by
  decide +kernel
theorem c1401trr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401trr.values = true := by
  decide +kernel
theorem c1401tr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1401trl c1401trr (by decide +kernel) c1401trl_closed c1401trr_closed
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1401tl c1401tr (by decide +kernel) c1401tl_closed c1401tr_closed
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 22856317217
noncomputable def c1402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff43fdcff4cfdc0f70fdf3f4ff10fc73f103c4030f0c3031c3c7ff1
noncomputable def c1402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffff3cfccff30fffcf3ff38cf3f338c323038cce3f383f3
noncomputable def c1402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1402tl c1402tr
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1402t⟩
theorem c1402tl_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tl.values = true := by
  decide +kernel
theorem c1402tr_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tr.values = true := by
  decide +kernel
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1402tl c1402tr (by decide +kernel) c1402tl_closed c1402tr_closed
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 22984317217
noncomputable def c1403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff43fdcff4cfdc0f70fdf3f4ff10fc73f103c4030f0c3031c3c7ff1
noncomputable def c1403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffff3cfccff30fffcf3ff38cf3f338c323038cce3f383f3
noncomputable def c1403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1403tl c1403tr
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1403t⟩
theorem c1403tl_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tl.values = true := by
  decide +kernel
theorem c1403tr_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tr.values = true := by
  decide +kernel
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1403tl c1403tr (by decide +kernel) c1403tl_closed c1403tr_closed
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 23048317237
noncomputable def c1404tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3f730fd003c7f3cc300c700f1ccf33c0cc0cf33000c000c0f03030330f3cc
noncomputable def c1404tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3fff0ffc03fffffc8300ec0ffc3ff2cffc8cff203fcb0ff2f3fc8fff2
noncomputable def c1404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1404tl c1404tr
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1404t⟩
theorem c1404tl_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tl.values = true := by
  decide +kernel
theorem c1404tr_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tr.values = true := by
  decide +kernel
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1404tl c1404tr (by decide +kernel) c1404tl_closed c1404tr_closed
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 23048317337
noncomputable def c1405tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810001480ca050d7dd775e8000abbea9910d780775e801500000a0405c8077d4c017375df5300006a9018000000000601053800018000017d520500028efaa64
noncomputable def c1405tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15001de65c0545d779b7000abbcf288a868efa7d22a1abbe9f48002800040e000baa410380545f546c12a1a3baeef4a86aeebbbd2a0a0000e080028ef3ca2
noncomputable def c1405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722225609629) c1405tl c1405tr
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x177d0efabaee01defaa6a905dd63bac0018000), (unpackWindows 5 3 5 0x150d015054140028000), c1405t⟩
theorem c1405tl_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405tl.values = true := by
  decide +kernel
theorem c1405tr_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405tr.values = true := by
  decide +kernel
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722225609629) c1405tl c1405tr (by decide +kernel) c1405tl_closed c1405tr_closed
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 24520317217
noncomputable def c1406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c800e03f4cfd0ff40f1c3c403100c3c30c0c403d
noncomputable def c1406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffc3c3cf0cfc3cf380c3033b0ce0f3b0c3
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1406t⟩
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tl.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tr.values = true := by
  decide +kernel
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 24840317217
noncomputable def c1407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fd33f43fdc0f70f10fc70fdc0c4ff0ffc0cf000c3c30f3c00f1
noncomputable def c1407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ff3f0c3ff0f0cfce330f3c3cc38c0e0c3b33230c83323cc8cce
noncomputable def c1407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1407tl c1407tr
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1407t⟩
theorem c1407tl_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tl.values = true := by
  decide +kernel
theorem c1407tr_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tr.values = true := by
  decide +kernel
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1407tl c1407tr (by decide +kernel) c1407tl_closed c1407tr_closed
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 25160317217
noncomputable def c1408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ef03b3fd33f7cfd30cb0f1c0f703100c3c3003c70fd
noncomputable def c1408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff3fcfff3cfffcf30fcffcef338fce33cf3f3
noncomputable def c1408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1408tl c1408tr
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1408t⟩
theorem c1408tl_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tl.values = true := by
  decide +kernel
theorem c1408tr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tr.values = true := by
  decide +kernel
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1408tl c1408tr (by decide +kernel) c1408tl_closed c1408tr_closed
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 25416317217
noncomputable def c1409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff43fdcff4cfdc0f70fdf3f4ff10fc73f103c4030f0c3031c3c7ff1
noncomputable def c1409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffff3cfccff30fffcf3ff38cf3f338c323038cce3f383f3
noncomputable def c1409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1409tl c1409tr
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1409t⟩
theorem c1409tl_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tl.values = true := by
  decide +kernel
theorem c1409tr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tr.values = true := by
  decide +kernel
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1409tl c1409tr (by decide +kernel) c1409tl_closed c1409tr_closed
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 392693297
noncomputable def c1410tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c40cf1cc030c031003c43330cccc33030000c0303000cc0300c
noncomputable def c1410tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0033c00f300e0cc3b330e33337303200334c0cd03334300e
noncomputable def c1410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c1410tl c1410tr
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1410t⟩
theorem c1410tl_closed : every (GhostNGram.checkLocal c1410M c1410S 2) c1410tl.values = true := by
  decide +kernel
theorem c1410tr_closed : every (GhostNGram.checkLocal c1410M c1410S 2) c1410tr.values = true := by
  decide +kernel
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 2) c1410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c1410tl c1410tr (by decide +kernel) c1410tl_closed c1410tr_closed
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 392709297
noncomputable def c1411tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ccccc0300ccc0300330000c03030cc0c03330
noncomputable def c1411tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd333c400cd30334c0f1ccc30c031003c40cf1
noncomputable def c1411tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c1411tll c1411tlr
noncomputable def c1411trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc003cc038330eccc3b3332cc0c803320ccc8300e
noncomputable def c1411trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f30cccc30f30cf0c30030cc0c30c30c0cc3
noncomputable def c1411tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c1411trl c1411trr
noncomputable def c1411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1411tl c1411tr
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1411t⟩
theorem c1411tll_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tll.values = true := by
  decide +kernel
theorem c1411tlr_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tlr.values = true := by
  decide +kernel
theorem c1411tl_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c1411tll c1411tlr (by decide +kernel) c1411tll_closed c1411tlr_closed
theorem c1411trl_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411trl.values = true := by
  decide +kernel
theorem c1411trr_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411trr.values = true := by
  decide +kernel
theorem c1411tr_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c1411trl c1411trr (by decide +kernel) c1411trl_closed c1411trr_closed
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1411tl c1411tr (by decide +kernel) c1411tl_closed c1411tr_closed
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 392773297
noncomputable def c1412tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc030c0310ffc33ff00c03033f0ccfc33030000c0303000fc00ff0
noncomputable def c1412tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3000cf0030c03833ce0ff380ffd33ff4c0fd03fc400fd30ff73032
noncomputable def c1412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1412tl c1412tr
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1412t⟩
theorem c1412tl_closed : every (GhostNGram.checkLocal c1412M c1412S 2) c1412tl.values = true := by
  decide +kernel
theorem c1412tr_closed : every (GhostNGram.checkLocal c1412M c1412S 2) c1412tr.values = true := by
  decide +kernel
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 2) c1412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1412tl c1412tr (by decide +kernel) c1412tl_closed c1412tr_closed
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 392781297
noncomputable def c1413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f7ff1c0f73f1f3c43f13fc70f1c0c40f1303003030c3c30f030cf1
noncomputable def c1413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03ff3b003f33bc0e3338fce30c8ffdfff43fd33f7cfdcff4c0e
noncomputable def c1413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1413tl c1413tr
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1413t⟩
theorem c1413tl_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tl.values = true := by
  decide +kernel
theorem c1413tr_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tr.values = true := by
  decide +kernel
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1413tl c1413tr (by decide +kernel) c1413tl_closed c1413tr_closed
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 392797297
noncomputable def c1414tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xce59e5ea1d0056797a8742e59e5ea1d0ac2801e7d82e58f9f9f033963e7e7c0ed3a0079f600003e7e7c02e59e5f9f03396797e7c0ed3a0022c7000000001800000f9ea050ac28008b1c0159e5f9f000563e7e7c0
noncomputable def c1414tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x67680f3e7d739ccfcfcb1676800796f405ccfcfcb1ce72bf3f2c4002cfcfcb12e733f3f2c405cafcfcb101580f3e654002afcfcb10000000ca04b963e7a874ce58f9ea1d0056000028100013f3ca04b9cafcfcb1
noncomputable def c1414tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23150962804) c1414tll c1414tlr
noncomputable def c1414trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xce72f9f98f805cbe7e63e2e72f9f98fb39cf97e63e0173e5f98f8b9cf97e63e000af9f98f8002800060e2b0a0000e0bb4e80003822e59e7cfbe4b9603cbef9ce580f2fbe405679f3ef9ce59e7cfbe72ce801ea2e
noncomputable def c1414trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32c879f3f6b0021e7cfdacac879f3f6b2b200f2fdacacef9f3d53cb3be7cf54f2c803cbf6b2b3a0f2f54e9db0000f23000be7cf4ce9d38000403cb3a0f3e9398538000403616c0003c8f2ce83cbd53
noncomputable def c1414tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 742630685262) c1414trl c1414trr
noncomputable def c1414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1776505851641) c1414tl c1414tr
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xf9fbcbf001ef3e60f3c1e58000), (unpackWindows 13 3 5 0x769dcb3a567739c97390172ced3396172c015856140028000), c1414t⟩
theorem c1414tll_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414tll.values = true := by
  decide +kernel
theorem c1414tlr_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414tlr.values = true := by
  decide +kernel
theorem c1414tl_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23150962804) c1414tll c1414tlr (by decide +kernel) c1414tll_closed c1414tlr_closed
theorem c1414trl_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414trl.values = true := by
  decide +kernel
theorem c1414trr_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414trr.values = true := by
  decide +kernel
theorem c1414tr_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 742630685262) c1414trl c1414trr (by decide +kernel) c1414trl_closed c1414trr_closed
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1776505851641) c1414tl c1414tr (by decide +kernel) c1414tl_closed c1414tr_closed
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 392693337
noncomputable def c1415tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c400f130030300ccc0303330cccc33030000c0303000cc0000c
noncomputable def c1415tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc38f0030c03b300e0cc380ccd3333400cd033c4ccf1303373032
noncomputable def c1415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c1415tl c1415tr
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1415t⟩
theorem c1415tl_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415tl.values = true := by
  decide +kernel
theorem c1415tr_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415tr.values = true := by
  decide +kernel
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c1415tl c1415tr (by decide +kernel) c1415tl_closed c1415tr_closed
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 392773337
noncomputable def c1416tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300ccc030000c0ffc33ff03003033f0ccfc33030000c0303000fc00ff0
noncomputable def c1416tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff38f003cc0c8300e0cf38c3fd03ff400fd003c40ff1303f4cffd
noncomputable def c1416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1416tl c1416tr
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1416t⟩
theorem c1416tl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tl.values = true := by
  decide +kernel
theorem c1416tr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tr.values = true := by
  decide +kernel
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1416tl c1416tr (by decide +kernel) c1416tl_closed c1416tr_closed
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1417M : Machine 4 := unpackMachine4 392781337
noncomputable def c1417tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03300c3033c3000c303030c000c
noncomputable def c1417tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc7cf103c70f133c43f1
noncomputable def c1417tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1417tll c1417tlr
noncomputable def c1417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cfceff38cce303bc0ef33bffdcff4ffdf3f40fdc3f4cfd0ff4c32
noncomputable def c1417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1417tl c1417tr
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1417t⟩
theorem c1417tll_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tll.values = true := by
  decide +kernel
theorem c1417tlr_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tlr.values = true := by
  decide +kernel
theorem c1417tl_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1417tll c1417tlr (by decide +kernel) c1417tll_closed c1417tlr_closed
theorem c1417tr_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tr.values = true := by
  decide +kernel
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1417tl c1417tr (by decide +kernel) c1417tl_closed c1417tr_closed
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 392797337
noncomputable def c1418tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1475e25400061d789501580000a0400000032810001140ca04002a28ebb0000abc3aec00560114714000000006000005e281802b0a0022870056397876c
noncomputable def c1418tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xacdd1cbc4b2b37872f12cacde1d7946614e000100c0003af1403000a0001838002de2860e66e48a397759b92f0e5dd2b0a0000e08acdd1d7946
noncomputable def c1418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23147257249) c1418tl c1418tr
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x72f1875e8eb811475e2bc3914761cba39778a00040000), (unpackWindows 5 3 5 0x159b015856140028000), c1418t⟩
theorem c1418tl_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418tl.values = true := by
  decide +kernel
theorem c1418tr_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418tr.values = true := by
  decide +kernel
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23147257249) c1418tl c1418tr (by decide +kernel) c1418tl_closed c1418tr_closed
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 392677357
noncomputable def c1419tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f13c3c7c031003c430f10c033300c000c0c030f00c0c031
noncomputable def c1419tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00ff00e0000f0003cc0c8300e00034c00df0034f00e
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c1419t⟩
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tl.values = true := by
  decide +kernel
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tr.values = true := by
  decide +kernel
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 392693357
noncomputable def c1420tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c40cf1cc030c031003c43330cccc33030000c0303000cc0300c
noncomputable def c1420tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc38f0030c03b300e0cc380ccd3333400cd00034c00d303373032
noncomputable def c1420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c1420tl c1420tr
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1420t⟩
theorem c1420tl_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420tl.values = true := by
  decide +kernel
theorem c1420tr_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420tr.values = true := by
  decide +kernel
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c1420tl c1420tr (by decide +kernel) c1420tl_closed c1420tr_closed
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 392717357
noncomputable def c1421tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaadcb8eb5401540000a04aada1ceb542ab6e73ad50aadf1ceb542a8a0022c70002da5cb34000000006000005a4818000016962050aad810eb54
noncomputable def c1421tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x155c75a5b405572d2da10154875a5b405539d696d00012e5a45405522d2da10001240ca040004b102810154045a4540553ad2da1
noncomputable def c1421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1421tll c1421tlr
noncomputable def c1421trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x72d2403000a8b4b0acaadf1d6aca2ab72e5ab2945380004032ab6045ab28aada1d6aca000a0001438002da4850e000b6961b08aadb9d6aca
noncomputable def c1421trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15bcb4b98d5bada5c75b015a8b4b98c056bad2e6356eae739d6d5baf1ce75b56ea0021d6d5ba810e75b56ea8739d6d5bacb8e75b
noncomputable def c1421tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732769323) c1421trl c1421trr
noncomputable def c1421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815529858) c1421tl c1421tr
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x2d2e5a58972dc759ceb21d6022dcb49d6922d2971dc739ce721ce021d69200040000), (unpackWindows 5 3 5 0x155b015455140028000), c1421t⟩
theorem c1421tll_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tll.values = true := by
  decide +kernel
theorem c1421tlr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tlr.values = true := by
  decide +kernel
theorem c1421tl_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1421tll c1421tlr (by decide +kernel) c1421tll_closed c1421tlr_closed
theorem c1421trl_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421trl.values = true := by
  decide +kernel
theorem c1421trr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421trr.values = true := by
  decide +kernel
theorem c1421tr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732769323) c1421trl c1421trr (by decide +kernel) c1421trl_closed c1421trr_closed
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815529858) c1421tl c1421tr (by decide +kernel) c1421tl_closed c1421tr_closed
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 392773357
noncomputable def c1422tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c403f1cc0333ff00c030c03103fc033f0ccfc030f0000c000f0cc3c03ff0
noncomputable def c1422tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fce3c00c30cecc0c8300e0cf38c3fd03ff4c0fd000f4c03d00ff4cffd
noncomputable def c1422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1422tl c1422tr
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1422t⟩
theorem c1422tl_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422tl.values = true := by
  decide +kernel
theorem c1422tr_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422tr.values = true := by
  decide +kernel
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1422tl c1422tr (by decide +kernel) c1422tl_closed c1422tr_closed
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 392781357
noncomputable def c1423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f703d30f7ff1cfc4ff100f7cf1c3c4cf1c0c40303033c0c03c43f1
noncomputable def c1423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c033f3bfce3338c0ef03bccefff73fd3ff7cfdc3f4cfd0ff4c32
noncomputable def c1423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1423tl c1423tr
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1423t⟩
theorem c1423tl_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tl.values = true := by
  decide +kernel
theorem c1423tr_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tr.values = true := by
  decide +kernel
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1423tl c1423tr (by decide +kernel) c1423tl_closed c1423tr_closed
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 1672645397
noncomputable def c1424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc0ef00c00f03c70f100c0c0cc0c4c32
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1424t⟩
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  decide +kernel
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 2952645397
noncomputable def c1425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03cc32303bc03c0c40f100c0c0c00c70f1
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1425t⟩
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425t.values = true := by
  decide +kernel
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 5512645397
noncomputable def c1426tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f13c3c7c031003c430f10c033300c000c0c030f00c0c031
noncomputable def c1426tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf003cf0030003cc00ffc0380003cc0c8300e3c03b0003
noncomputable def c1426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c1426tl c1426tr
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c1426t⟩
theorem c1426tl_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tl.values = true := by
  decide +kernel
theorem c1426tr_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tr.values = true := by
  decide +kernel
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c1426tl c1426tr (by decide +kernel) c1426tl_closed c1426tr_closed
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 10632645397
noncomputable def c1427t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc00f3c00c000f0000f30320c0383003000c8c031003c4300c000c0000ccc0303032
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c1427t⟩
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 2) c1427t.values = true := by
  decide +kernel
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 11912645397
noncomputable def c1428t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc00f3c00c000f0c00c300e0000f3003003c7300c300c4c00c000c0000c0c0333032
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c1428t⟩
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 2) c1428t.values = true := by
  decide +kernel
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 15752645397
noncomputable def c1429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ff03f30ffc03f0c8c0e00ff0f1f0c40f1c0c40303033c0c30c4c32
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1429t⟩
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  decide +kernel
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 17032645397
noncomputable def c1430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcc0ef00c03f03c70f100c0c0cc0c4c32
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1430t⟩
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  decide +kernel
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 18312645397
noncomputable def c1431t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03f3c00c003f0c00c300e0000f3003003c7300c300c4c00c000c0000c0c0333032
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c1431t⟩
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431t.values = true := by
  decide +kernel
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 22152645397
noncomputable def c1432tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f1003c430f1cc3c4c031000c0300ccc033c031
noncomputable def c1432tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fc003f300fff00ecc0c8300e3c038f003
noncomputable def c1432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c1432tl c1432tr
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c1432t⟩
theorem c1432tl_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tl.values = true := by
  decide +kernel
theorem c1432tr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tr.values = true := by
  decide +kernel
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c1432tl c1432tr (by decide +kernel) c1432tl_closed c1432tr_closed
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 24712645397
noncomputable def c1433tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a8a0000e0800000032810000e40ca04055468eba12a8a0022470aabca389340000000060000051c8180000128d1c500550000281
noncomputable def c1433tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1551c4a37c002e251a2b55da894714d576e251c5300011a3900c0550112897000b4721438aabca346ba514e000100c002a251a2b
noncomputable def c1433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1433tl c1433tr
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x251c4a348e24044b128a2518d1d47200040000), (unpackWindows 5 3 5 0x1557015455140028000), c1433t⟩
theorem c1433tl_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433tl.values = true := by
  decide +kernel
theorem c1433tr_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433tr.values = true := by
  decide +kernel
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1433tl c1433tr (by decide +kernel) c1433tl_closed c1433tr_closed
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 392693437
noncomputable def c1434tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x61720003a80acb8008c9cbb2e002327005603ae894000000006000003b7218000012dc8600ac28008c9c
noncomputable def c1434tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbb2eadcb6c0002ab72db02b2eadcb6c0acbf6aedb02b2e002b6c2ecb800adb0000bdabb6c2ecbf6aedb0
noncomputable def c1434tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1751407136416) c1434tlll c1434tllr
noncomputable def c1434tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1580eba370ac8801dab8bb220076ae0acbcb72db02b2eedcb6c2ecbbb72db0000b2dcb6c2ecbcb72db0
noncomputable def c1434tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1580ed5d159760000ba965d80ed6ee400055db91501580000a0400000032810001b90ca040006e5b915
noncomputable def c1434tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1749666162908) c1434tlrl c1434tlrr
noncomputable def c1434tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733425072) c1434tll c1434tlr
noncomputable def c1434trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x65d8056e5759766e5bbc90158056e57597655dbbc90158056ef25976015bbc90159576ef240566e5bbc9
noncomputable def c1434trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2b0a0000e0aecb801d76565d800015d4ac2801d76565d9576e5740566e5b95d65d9b96e574acb801d765
noncomputable def c1434trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23175477597) c1434trll c1434trlr
noncomputable def c1434trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2b2fdab99b8acb800a66ebb2e00299b8002cb7260e000a0001838002ab7260e000aedc983aecb801d656
noncomputable def c1434trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x65ce000100eecbcb7266e614e000100eecbbb7266e2b2eadc99baecbab7266e2b2eedc99b8acbcb7266e
noncomputable def c1434trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3215846991470) c1434trrl c1434trrr
noncomputable def c1434tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3215722546050) c1434trl c1434trr
noncomputable def c1434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1749666191173) c1434tl c1434tr
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x7772dd5db02b60ed65b93b7256e5dab80050000), (unpackWindows 7 3 5 0x1765cacbb2ec015856140028000), c1434t⟩
theorem c1434tlll_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tlll.values = true := by
  decide +kernel
theorem c1434tllr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tllr.values = true := by
  decide +kernel
theorem c1434tll_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1751407136416) c1434tlll c1434tllr (by decide +kernel) c1434tlll_closed c1434tllr_closed
theorem c1434tlrl_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tlrl.values = true := by
  decide +kernel
theorem c1434tlrr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tlrr.values = true := by
  decide +kernel
theorem c1434tlr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1749666162908) c1434tlrl c1434tlrr (by decide +kernel) c1434tlrl_closed c1434tlrr_closed
theorem c1434tl_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733425072) c1434tll c1434tlr (by decide +kernel) c1434tll_closed c1434tlr_closed
theorem c1434trll_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434trll.values = true := by
  decide +kernel
theorem c1434trlr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434trlr.values = true := by
  decide +kernel
theorem c1434trl_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23175477597) c1434trll c1434trlr (by decide +kernel) c1434trll_closed c1434trlr_closed
theorem c1434trrl_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434trrl.values = true := by
  decide +kernel
theorem c1434trrr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434trrr.values = true := by
  decide +kernel
theorem c1434trr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3215846991470) c1434trrl c1434trrr (by decide +kernel) c1434trrl_closed c1434trrr_closed
theorem c1434tr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3215722546050) c1434trl c1434trr (by decide +kernel) c1434trl_closed c1434trr_closed
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1749666191173) c1434tl c1434tr (by decide +kernel) c1434tl_closed c1434tr_closed
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 392701437
noncomputable def c1435tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x16b966732005a8019cc82dea006732005ab32ccc8016f9ccab1005a832ccc8016b9cb332005bb332ac4016e0ccab10002b332ac4000b964ab1000000001802a8a0022a7145a8000ca0000a0ccab10002e732ac4
noncomputable def c1435tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2e58eba900019cb1c54000658e71501540cb1c54000658e2810000c738a04000332c71501540000a0405ae739cc82deb9ce732005ab339cc8016a0ce7320b7a8339cc82deacce73200000003281
noncomputable def c1435tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 788904123592) c1435tll c1435tlr
noncomputable def c1435trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2e72c8ba000accb22e805bb32c8ba000a0cb22e8aa28000382000a000143805b832c8ba016f9ce595405bb339655000b9ce595405b8339655000b96659540028339655000acce5954002e72c75d
noncomputable def c1435trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x58e72c93b01620cb24ec058b32c93b01639ce64cc058b3399332de2cce64ccb78e73993301620ce64cc058e5999332de396664cc0588019933000b963a2e945380004032de200664ccb788339933
noncomputable def c1435tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24670030010) c1435trl c1435trr
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815632981) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x339cb3390673966400ce58ece58ccb01960000), (unpackWindows 5 3 5 0xb7015455140028000), c1435t⟩
theorem c1435tll_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435tll.values = true := by
  decide +kernel
theorem c1435tlr_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435tlr.values = true := by
  decide +kernel
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 788904123592) c1435tll c1435tlr (by decide +kernel) c1435tll_closed c1435tlr_closed
theorem c1435trl_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435trl.values = true := by
  decide +kernel
theorem c1435trr_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435trr.values = true := by
  decide +kernel
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24670030010) c1435trl c1435trr (by decide +kernel) c1435trl_closed c1435trr_closed
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815632981) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 392709437
noncomputable def c1436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc3bc0330c8c0e0c380f1c3c4c3c00c3c30c0c4ccd
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1436t⟩
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  decide +kernel
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 392773437
noncomputable def c1437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcf3f03fccff3c3c00c3c3030f0cfc
noncomputable def c1437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc323038cfdc0c40f1c3c7cfd
noncomputable def c1437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1437tl c1437tr
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1437t⟩
theorem c1437tl_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tl.values = true := by
  decide +kernel
theorem c1437tr_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tr.values = true := by
  decide +kernel
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1437tl c1437tr (by decide +kernel) c1437tl_closed c1437tr_closed
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 392781437
noncomputable def c1438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc703dcfc7cf10fc4ff1c3c703103c4c3c00c3c30f0f0cf1
noncomputable def c1438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3bc03f33bc0e3338fce30c8ffdfff43fd33f7cfdcff4c0e
noncomputable def c1438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1438tl c1438tr
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1438t⟩
theorem c1438tl_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tl.values = true := by
  decide +kernel
theorem c1438tr_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tr.values = true := by
  decide +kernel
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1438tl c1438tr (by decide +kernel) c1438tl_closed c1438tr_closed
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 392653537
noncomputable def c1439tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c3fc3ff000f03f000c00f0c3c33f0
noncomputable def c1439tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3031cff0ffcfff3cfc03f30fc33f03fc
noncomputable def c1439tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1439tll c1439tlr
noncomputable def c1439trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cdc0370cd0f34ff1c3c43f1cfc7ff1
noncomputable def c1439trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cfceff38cceff34c32303bcce
noncomputable def c1439tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1439trl c1439trr
noncomputable def c1439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1439tl c1439tr
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1439t⟩
theorem c1439tll_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tll.values = true := by
  decide +kernel
theorem c1439tlr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tlr.values = true := by
  decide +kernel
theorem c1439tl_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1439tll c1439tlr (by decide +kernel) c1439tll_closed c1439tlr_closed
theorem c1439trl_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439trl.values = true := by
  decide +kernel
theorem c1439trr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439trr.values = true := by
  decide +kernel
theorem c1439tr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1439trl c1439trr (by decide +kernel) c1439trl_closed c1439trr_closed
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1439tl c1439tr (by decide +kernel) c1439tl_closed c1439tr_closed
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 392661537
noncomputable def c1440tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fc30f3c3c03f0ff000c03f0cfc3ff0
noncomputable def c1440tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ffcf3f03fccff3ffc
noncomputable def c1440tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1440tll c1440tlr
noncomputable def c1440trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd03370cd0f3400dcfc4ff1ffc700d
noncomputable def c1440trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cfceff38cceff34c32303bcce
noncomputable def c1440tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1440trl c1440trr
noncomputable def c1440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1440tl c1440tr
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1440t⟩
theorem c1440tll_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tll.values = true := by
  decide +kernel
theorem c1440tlr_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tlr.values = true := by
  decide +kernel
theorem c1440tl_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1440tll c1440tlr (by decide +kernel) c1440tll_closed c1440tlr_closed
theorem c1440trl_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440trl.values = true := by
  decide +kernel
theorem c1440trr_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440trr.values = true := by
  decide +kernel
theorem c1440tr_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1440trl c1440trr (by decide +kernel) c1440trl_closed c1440trr_closed
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1440tl c1440tr (by decide +kernel) c1440tl_closed c1440tr_closed
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 392669537
noncomputable def c1441tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f0c3c3fc3ff000f3cf00fc30f000c00f033c33f0
noncomputable def c1441tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1fff0031c0c43fccff0cfc03f30fcf3f0ffc
noncomputable def c1441tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1441tll c1441tlr
noncomputable def c1441trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff340320f373cd3f3700d0337ff1cfc4ff100370cd
noncomputable def c1441trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc03cf38fceff38ccef3380ce0038c0ec3383ce
noncomputable def c1441tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1441trl c1441trr
noncomputable def c1441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1441tl c1441tr
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1441t⟩
theorem c1441tll_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tll.values = true := by
  decide +kernel
theorem c1441tlr_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tlr.values = true := by
  decide +kernel
theorem c1441tl_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1441tll c1441tlr (by decide +kernel) c1441tll_closed c1441tlr_closed
theorem c1441trl_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441trl.values = true := by
  decide +kernel
theorem c1441trr_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441trr.values = true := by
  decide +kernel
theorem c1441tr_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1441trl c1441trr (by decide +kernel) c1441trl_closed c1441trr_closed
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1441tl c1441tr (by decide +kernel) c1441tl_closed c1441tr_closed
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 392693537
noncomputable def c1442tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2aaac732ca8000b1ccb2a0aaac732ca82aaacccb2a0002a2f1ca8000acccb2a2aaab332ca82aaa8bb32a0aa28008b9cabb60022e700004b321800000000060000047321800154045e252aaaa2ecca8
noncomputable def c1442tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5554045d9140555d99ac9555c00036840005e39915000199664555550117ab10000000ca0555701178ec01540000a04aaaa2f1cb82aab2ccb2a2aaacb32ca8aaaa8bc72e00006643281
noncomputable def c1442tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 749939880) c1442tll c1442tlr
noncomputable def c1442trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa0001438002b33250e2a8a0000e08055665995555559966556aed8000382015578e65540555d99955555576665540556659ac9015578e6b255555e39ac955559966b255555e39955
noncomputable def c1442trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x514e000100ddb380004032aab2cc9598aaac732566aaab1cc959aaaacb325662aaaccc9598aaaa2f1566aaaa8bc5598aaaa2ec566000b2cc943aaaa800875eaaaa8bb159aaaab332566
noncomputable def c1442tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745743630) c1442trl c1442trr
noncomputable def c1442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1466024172233) c1442tl c1442tr
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19966f1cdd99022f2cca399333245e28bb00040000), (unpackWindows 9 3 5 0x55dbaaaa55555572aaa015455140028000), c1442t⟩
theorem c1442tll_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442tll.values = true := by
  decide +kernel
theorem c1442tlr_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442tlr.values = true := by
  decide +kernel
theorem c1442tl_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 749939880) c1442tll c1442tlr (by decide +kernel) c1442tll_closed c1442tlr_closed
theorem c1442trl_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442trl.values = true := by
  decide +kernel
theorem c1442trr_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442trr.values = true := by
  decide +kernel
theorem c1442tr_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745743630) c1442trl c1442trr (by decide +kernel) c1442trl_closed c1442trr_closed
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1466024172233) c1442tl c1442tr (by decide +kernel) c1442tl_closed c1442tr_closed
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 392709537
noncomputable def c1443tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2de52ae4000a8acab90002ca52ae40000fbcaa70002a2afba8000b594ab900004a5579400015955e500005e55180000000006000004aaf18001540455e50aa28008a9c
noncomputable def c1443tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x555e5265501548ac99540554a52655015559558f40555e5563d0155594995400055f7815015404558f400055e328101540000a04000000328100012a8ca040554a5563d
noncomputable def c1443tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 749415140) c1443tll c1443tlr
noncomputable def c1443trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2de4ccaa000a8ab32a8002ca4ccaa000b5955438002de5550e000b59332a8002a2af50e000b2abd4380003ef03820154fbc9954aa28000382000a0001438002ca5550e
noncomputable def c1443trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x17379564cc003d5f7943017204564cc05cca55933017359564cc05ca2b293301732aca4cc05cd652933514e000100c05cca529330173794a4cc05cbef2933
noncomputable def c1443tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 749391018) c1443trl c1443trr
noncomputable def c1443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22895339093) c1443tl c1443tr
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x157def2ad65594aa0455f794ab24565794ab294a52955e8abc0040000), (unpackWindows 4 3 5 0x15455140028000), c1443t⟩
theorem c1443tll_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443tll.values = true := by
  decide +kernel
theorem c1443tlr_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443tlr.values = true := by
  decide +kernel
theorem c1443tl_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 749415140) c1443tll c1443tlr (by decide +kernel) c1443tll_closed c1443tlr_closed
theorem c1443trl_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443trl.values = true := by
  decide +kernel
theorem c1443trr_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443trr.values = true := by
  decide +kernel
theorem c1443tr_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 749391018) c1443trl c1443trr (by decide +kernel) c1443trl_closed c1443trr_closed
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22895339093) c1443tl c1443tr (by decide +kernel) c1443tl_closed c1443tr_closed
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 392733537
noncomputable def c1444tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffc0c3cf0f33f000c0c300fc0ff0
noncomputable def c1444tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ffcc0c73fc33f3cfc0ff0ffc
noncomputable def c1444tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1444tll c1444tlr
noncomputable def c1444trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff7ff10fc73f13fc703d
noncomputable def c1444trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cfceff38ccefff4c32303bcce
noncomputable def c1444tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1444trl c1444trr
noncomputable def c1444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1444tl c1444tr
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1444t⟩
theorem c1444tll_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tll.values = true := by
  decide +kernel
theorem c1444tlr_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tlr.values = true := by
  decide +kernel
theorem c1444tl_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1444tll c1444tlr (by decide +kernel) c1444tll_closed c1444tlr_closed
theorem c1444trl_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444trl.values = true := by
  decide +kernel
theorem c1444trr_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444trr.values = true := by
  decide +kernel
theorem c1444tr_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1444trl c1444trr (by decide +kernel) c1444trl_closed c1444trr_closed
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1444tl c1444tr (by decide +kernel) c1444tl_closed c1444tr_closed
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 392741537
noncomputable def c1445tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c03f30fc3fc3ff000c03f0cfc0c3c
noncomputable def c1445tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7c3103c70f1fff30310ff33fc3ff0c31
noncomputable def c1445tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1445tll c1445tlr
noncomputable def c1445trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff4cfdf3f43fd30f7c3d3fc7ff1c0f70fd
noncomputable def c1445trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f338fceff38c0efff4c32f0c8cce
noncomputable def c1445tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1445trl c1445trr
noncomputable def c1445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1445tl c1445tr
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1445t⟩
theorem c1445tll_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tll.values = true := by
  decide +kernel
theorem c1445tlr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tlr.values = true := by
  decide +kernel
theorem c1445tl_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1445tll c1445tlr (by decide +kernel) c1445tll_closed c1445tlr_closed
theorem c1445trl_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445trl.values = true := by
  decide +kernel
theorem c1445trr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445trr.values = true := by
  decide +kernel
theorem c1445tr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1445trl c1445trr (by decide +kernel) c1445trl_closed c1445trr_closed
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1445tl c1445tr (by decide +kernel) c1445tl_closed c1445tr_closed
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 392749537
noncomputable def c1446tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3cf0f0ff000c03f0cfc3ff0
noncomputable def c1446tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ffcc0c73fc33f3cfc0ff0ffc
noncomputable def c1446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1446tll c1446tlr
noncomputable def c1446trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff7ff10fc73f13fc703d
noncomputable def c1446trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cfceff38ccefff4c32303bcce
noncomputable def c1446tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1446trl c1446trr
noncomputable def c1446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1446tl c1446tr
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1446t⟩
theorem c1446tll_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tll.values = true := by
  decide +kernel
theorem c1446tlr_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tlr.values = true := by
  decide +kernel
theorem c1446tl_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1446tll c1446tlr (by decide +kernel) c1446tll_closed c1446tlr_closed
theorem c1446trl_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446trl.values = true := by
  decide +kernel
theorem c1446trr_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446trr.values = true := by
  decide +kernel
theorem c1446tr_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1446trl c1446trr (by decide +kernel) c1446trl_closed c1446trr_closed
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1446tl c1446tr (by decide +kernel) c1446tl_closed c1446tr_closed
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 392773537
noncomputable def c1447tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f03f000c0cf0f3c33f0
noncomputable def c1447tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c4ffcfff03fcc3f0cfcf3f33fc
noncomputable def c1447tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1447tll c1447tlr
noncomputable def c1447trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fdc0f70fd0ff4ff1c3c43f1cfc7ff1
noncomputable def c1447trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cfceff38ccefff4c32303bcce
noncomputable def c1447tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1447trl c1447trr
noncomputable def c1447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1447tl c1447tr
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1447t⟩
theorem c1447tll_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tll.values = true := by
  decide +kernel
theorem c1447tlr_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tlr.values = true := by
  decide +kernel
theorem c1447tl_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1447tll c1447tlr (by decide +kernel) c1447tll_closed c1447tlr_closed
theorem c1447trl_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447trl.values = true := by
  decide +kernel
theorem c1447trr_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447trr.values = true := by
  decide +kernel
theorem c1447tr_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1447trl c1447trr (by decide +kernel) c1447trl_closed c1447trr_closed
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1447tl c1447tr (by decide +kernel) c1447tl_closed c1447tr_closed
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 392781537
noncomputable def c1448tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fc30f3c3c03f0ff000c03f0cfc3ff0
noncomputable def c1448tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c4ffcf3f03fccff3ffc
noncomputable def c1448tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1448tll c1448tlr
noncomputable def c1448trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3f43fdcff7ff10fc73f13fc703d
noncomputable def c1448trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cfceff38cce30c8c0ef03bcce
noncomputable def c1448tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1448trl c1448trr
noncomputable def c1448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1448tl c1448tr
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1448t⟩
theorem c1448tll_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tll.values = true := by
  decide +kernel
theorem c1448tlr_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tlr.values = true := by
  decide +kernel
theorem c1448tl_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1448tll c1448tlr (by decide +kernel) c1448tll_closed c1448tlr_closed
theorem c1448trl_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448trl.values = true := by
  decide +kernel
theorem c1448trr_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448trr.values = true := by
  decide +kernel
theorem c1448tr_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1448trl c1448trr (by decide +kernel) c1448trl_closed c1448trr_closed
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1448tl c1448tr (by decide +kernel) c1448tl_closed c1448tr_closed
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 392797537
noncomputable def c1449tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf0cf3c00cf0303ccc0f0c33c0cfc33cf000fc00cf0000c00f300f3c333f0
noncomputable def c1449tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cf4c0fd300f40ff133fc4c33d00fc40cf1333c400f1303f0c031303c4c3f1
noncomputable def c1449tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c1449tll c1449tlr
noncomputable def c1449trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3383ccecfc3b330e0fc3830cecc03b30320c0380ffd00ff4c3fd33ff4330e
noncomputable def c1449trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff0f3fc3ccf0f3cc30cf0c0fc3cc30cf0030c30c3fce0cf3b33cecff383cc3
noncomputable def c1449tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c1449trl c1449trr
noncomputable def c1449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c1449tl c1449tr
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1449t⟩
theorem c1449tll_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449tll.values = true := by
  decide +kernel
theorem c1449tlr_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449tlr.values = true := by
  decide +kernel
theorem c1449tl_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c1449tll c1449tlr (by decide +kernel) c1449tll_closed c1449tlr_closed
theorem c1449trl_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449trl.values = true := by
  decide +kernel
theorem c1449trr_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449trr.values = true := by
  decide +kernel
theorem c1449tr_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c1449trl c1449trr (by decide +kernel) c1449trl_closed c1449trr_closed
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c1449tl c1449tr (by decide +kernel) c1449tl_closed c1449tr_closed
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 392693557
noncomputable def c1450tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c4c031003c4c0f1cccc0303c000c003300ccc3303c
noncomputable def c1450tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00f300e0cc3b330e33337303200334c0cd03334300e
noncomputable def c1450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c1450tl c1450tr
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1450t⟩
theorem c1450tl_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tl.values = true := by
  decide +kernel
theorem c1450tr_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tr.values = true := by
  decide +kernel
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c1450tl c1450tr (by decide +kernel) c1450tl_closed c1450tr_closed
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 392709557
noncomputable def c1451tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303340ccd333c4c0f1033c400cd300c4333ccccf3303c000c0303c00cf000f1
noncomputable def c1451tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc33f30c30c3ccc38f0033c30c300ecc0383332cc0c80332cccc8330e
noncomputable def c1451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1451tl c1451tr
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1451t⟩
theorem c1451tl_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451tl.values = true := by
  decide +kernel
theorem c1451tr_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451tr.values = true := by
  decide +kernel
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1451tl c1451tr (by decide +kernel) c1451tl_closed c1451tr_closed
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 392773557
noncomputable def c1452tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f03f000c0cf0f3c33f0
noncomputable def c1452tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7031cff0ffcfff00f1
noncomputable def c1452tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1452tll c1452tlr
noncomputable def c1452trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff70fdffc703d03f4cfd
noncomputable def c1452trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cfceff38ccefff4c32303bcce
noncomputable def c1452tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1452trl c1452trr
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1452t⟩
theorem c1452tll_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tll.values = true := by
  decide +kernel
theorem c1452tlr_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tlr.values = true := by
  decide +kernel
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1452tll c1452tlr (by decide +kernel) c1452tll_closed c1452tlr_closed
theorem c1452trl_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452trl.values = true := by
  decide +kernel
theorem c1452trr_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452trr.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1452trl c1452trr (by decide +kernel) c1452trl_closed c1452trr_closed
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 392781557
noncomputable def c1453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f40fd3fc43f1cfc7ff133c40f1c3c7c3c00c0c3cc0c7cf1
noncomputable def c1453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3bc03f33bc0e3338fce30c8ffdfff43fd33f7cfdcff4c0e
noncomputable def c1453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1453tl c1453tr
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1453t⟩
theorem c1453tl_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tl.values = true := by
  decide +kernel
theorem c1453tr_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tr.values = true := by
  decide +kernel
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1453tl c1453tr (by decide +kernel) c1453tl_closed c1453tr_closed
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 392797557
noncomputable def c1454tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1540000a040000003281015d79ea3d0b975e7a8f4ce5d79ea3d005721ba8f42e5c86ea3d0aa28008b9c000000006000005e7a894ed3a0022e7339721ba8f4
noncomputable def c1454tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x77680021b74b97010dee901733d472e4b9ccf51cb9ce733d472e4b9cb751cb9ce72dd472e4002b751cb90154045e655dda0000ea10172dd472e4002cf51cb9
noncomputable def c1454tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83169921) c1454tll c1454tlr
noncomputable def c1454trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xce7286e9d18002de7a746cbba00228d805ca1ba7462e7286e9d18aa28000382ed3a0000e0b39722f3ee9015c8bcfba4b9722f3ee97768045e7d4002800050e
noncomputable def c1454trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaeea2f3d53cbba8bcf54c002a2f3d2b2bba043754f2ee810dd53cbba045e93945380004032e7379e9d1b39cde7a7462bba045e93a9d38000403
noncomputable def c1454tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24929347398) c1454trl c1454trr
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3545228173033) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x179e90dd011745e604340040000), (unpackWindows 14 3 5 0x3b4ee5dd2bbb9ce4b9c80b977699cb8b9700ae015455140028000), c1454t⟩
theorem c1454tll_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454tll.values = true := by
  decide +kernel
theorem c1454tlr_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454tlr.values = true := by
  decide +kernel
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83169921) c1454tll c1454tlr (by decide +kernel) c1454tll_closed c1454tlr_closed
theorem c1454trl_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454trl.values = true := by
  decide +kernel
theorem c1454trr_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454trr.values = true := by
  decide +kernel
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24929347398) c1454trl c1454trr (by decide +kernel) c1454trl_closed c1454trr_closed
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3545228173033) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 392653577
noncomputable def c1455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cef00cc3230380ce03c70f100c0c3cc0c400d
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1455t⟩
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455t.values = true := by
  decide +kernel
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 392661577
noncomputable def c1456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33bc0330c8c0e03380f1c3c403100c0c3cc0c400d
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1456t⟩
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456t.values = true := by
  decide +kernel
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 392677577
noncomputable def c1457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x370f133c7cf1f0f303100c303030f00f1
noncomputable def c1457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03333bcce000c0ce30c8c0ef03b0ce
noncomputable def c1457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1457tl c1457tr
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1457t⟩
theorem c1457tl_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tl.values = true := by
  decide +kernel
theorem c1457tr_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tr.values = true := by
  decide +kernel
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1457tl c1457tr (by decide +kernel) c1457tl_closed c1457tr_closed
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 392693577
noncomputable def c1458tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f13c3c7c031003c430f10c0f3303c000c0c030f00c0c031
noncomputable def c1458tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00c00ce3033bc0ce0c038f00e00037000dcc0cbf00e
noncomputable def c1458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c1458tl c1458tr
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c1458t⟩
theorem c1458tl_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458tl.values = true := by
  decide +kernel
theorem c1458tr_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458tr.values = true := by
  decide +kernel
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c1458tl c1458tr (by decide +kernel) c1458tl_closed c1458tr_closed
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 392701577
noncomputable def c1459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33bc0330c8c0e03380f1c3c403100c0c3cc0c400d
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1459t⟩
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459t.values = true := by
  decide +kernel
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 392733577
noncomputable def c1460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33bc03303b0fd30c80ce00f40f1c3c4c3c00c0c30c0c40fd
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1460t⟩
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  decide +kernel
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 392741577
noncomputable def c1461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40f1c3c703100c0c3cf0f0c31
noncomputable def c1461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cccef3380ce30cbc32303b0ce
noncomputable def c1461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1461tl c1461tr
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1461t⟩
theorem c1461tl_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461tl.values = true := by
  decide +kernel
theorem c1461tr_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461tr.values = true := by
  decide +kernel
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1461tl c1461tr (by decide +kernel) c1461tl_closed c1461tr_closed
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 392749577
noncomputable def c1462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cef00cc3230380ce03c70f100c0c3cc0c403d
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1462t⟩
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462t.values = true := by
  decide +kernel
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 392781577
noncomputable def c1463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cef00cc3230380ce03c70f100c0c3cc0c403d
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1463t⟩
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463t.values = true := by
  decide +kernel
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 4232645597
noncomputable def c1464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf0038c0ef00c0f1c3c403100c0c3cc0c4c32
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1464t⟩
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  decide +kernel
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 5512645597
noncomputable def c1465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0f133c7cf1f0f303100c303030f00f1
noncomputable def c1465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333c00ff038003f00f00f
noncomputable def c1465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1465tl c1465tr
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1465t⟩
theorem c1465tl_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tl.values = true := by
  decide +kernel
theorem c1465tr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tr.values = true := by
  decide +kernel
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1465tl c1465tr (by decide +kernel) c1465tl_closed c1465tr_closed
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 10632645597
noncomputable def c1466tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3332cc0c80332033c400f1303c4ccf1cccf0033c0ccf0303c000c00330cc0f0c031
noncomputable def c1466tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333ccccf0033c3cc33f30cc0cf3c30cf0030c30c330e0c03b300eccc380cc3
noncomputable def c1466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c1466tl c1466tr
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1466t⟩
theorem c1466tl_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466tl.values = true := by
  decide +kernel
theorem c1466tr_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466tr.values = true := by
  decide +kernel
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c1466tl c1466tr (by decide +kernel) c1466tl_closed c1466tr_closed
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 11912645597
noncomputable def c1467tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3333c30cf0333ccf0f0cc3c0f0f0033ccc0f0c03c0c0f00330000c00c30000f00c3c
noncomputable def c1467tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c0ecc0383c0ecf3cb3332cc3c8300ecc0c80cf1333c400f1330c4c331303c73c32
noncomputable def c1467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1467tll c1467tlr
noncomputable def c1467trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc3cc30cf0c30030f33033cc0c30c300c0cf0033f00c3003ccc380003cc00c3303
noncomputable def c1467trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcccf3033c0ccf3cc3f3c0f3f03c00cf3c03c300fcc03c000fcf30cfcc33003c3c0f
noncomputable def c1467tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15555) c1467trl c1467trr
noncomputable def c1467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1467tl c1467tr
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1467t⟩
theorem c1467tll_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467tll.values = true := by
  decide +kernel
theorem c1467tlr_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467tlr.values = true := by
  decide +kernel
theorem c1467tl_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1467tll c1467tlr (by decide +kernel) c1467tll_closed c1467tlr_closed
theorem c1467trl_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467trl.values = true := by
  decide +kernel
theorem c1467trr_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467trr.values = true := by
  decide +kernel
theorem c1467tr_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15555) c1467trl c1467trr (by decide +kernel) c1467trl_closed c1467trr_closed
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1467tl c1467tr (by decide +kernel) c1467tl_closed c1467tr_closed
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 14472645597
noncomputable def c1468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc0ef00c0ff03c70f100c0c3cc0c4c32
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1468t⟩
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  decide +kernel
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 17032645597
noncomputable def c1469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc0ef00c0ff03c70f100c0c3cc0c4c32
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1469t⟩
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  decide +kernel
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 18312645597
noncomputable def c1470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcc0ef00cc3f03c70f100c0c3cc0c4c32
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1470t⟩
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  decide +kernel
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 456693237
noncomputable def c1471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc0d30c8c0ec0c40f100c000cc0330f1
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1471t⟩
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  decide +kernel
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 456693257
noncomputable def c1472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef00f0f13034c3200c703100c000cc0300f1
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1472t⟩
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  decide +kernel
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 456693277
noncomputable def c1473tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f1303c7c0f1003c4c031f00c700f130030000cc0030c030000c30030f00c3c00c
noncomputable def c1473tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf003fc0383003cc03b30320c038f00e000c8300dcc034000d3c3c7f0f1c00370032
noncomputable def c1473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c1473tl c1473tr
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1473t⟩
theorem c1473tl_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473tl.values = true := by
  decide +kernel
theorem c1473tr_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473tr.values = true := by
  decide +kernel
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c1473tl c1473tr (by decide +kernel) c1473tl_closed c1473tr_closed
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 456693297
noncomputable def c1474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc033034c32303b03103c700c00c000c00c70f1
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1474t⟩
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  decide +kernel
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 456693337
noncomputable def c1475tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c40cf130030c031003c43330cccc33030000c0303000cc0000c
noncomputable def c1475tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc38f0030c03b300e0cc380ccd3333400cd0c037300d303373032
noncomputable def c1475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c1475tl c1475tr
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1475t⟩
theorem c1475tl_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tl.values = true := by
  decide +kernel
theorem c1475tr_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tr.values = true := by
  decide +kernel
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c1475tl c1475tr (by decide +kernel) c1475tl_closed c1475tr_closed
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 456693357
noncomputable def c1476tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ccccc0000c300300330000c03030cc0c03330
noncomputable def c1476tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c4c0f1033c73031000c4c0310c0c400f1
noncomputable def c1476tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c1476tll c1476tlr
noncomputable def c1476trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33334c0cd03334f00d30034300dcc03400cd
noncomputable def c1476trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00f330e3c00f300ecc0c8f0320c038330e
noncomputable def c1476tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1476trl c1476trr
noncomputable def c1476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c1476tl c1476tr
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0xfcc3300), c1476t⟩
theorem c1476tll_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476tll.values = true := by
  decide +kernel
theorem c1476tlr_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476tlr.values = true := by
  decide +kernel
theorem c1476tl_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c1476tll c1476tlr (by decide +kernel) c1476tll_closed c1476tlr_closed
theorem c1476trl_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476trl.values = true := by
  decide +kernel
theorem c1476trr_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476trr.values = true := by
  decide +kernel
theorem c1476tr_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1476trl c1476trr (by decide +kernel) c1476trl_closed c1476trr_closed
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c1476tl c1476tr (by decide +kernel) c1476tl_closed c1476tr_closed
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 456693377
noncomputable def c1477t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00cf003cc0c800320c0c8300e0c03400f100034c00c000c0000c300c7300d
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c1477t⟩
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477t.values = true := by
  decide +kernel
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 456693397
noncomputable def c1478tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30034ccf100034c0f1300c400f1033c4c00ccccc0000c00cc000300c0c330300ccc00031
noncomputable def c1478tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0030c00f3003ccc3b300e0cc380003cc0c8cccd0c0c8c0cdcc03400cd03334300e
noncomputable def c1478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1478tl c1478tr
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1478t⟩
theorem c1478tl_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478tl.values = true := by
  decide +kernel
theorem c1478tr_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478tr.values = true := by
  decide +kernel
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1478tl c1478tr (by decide +kernel) c1478tl_closed c1478tr_closed
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 456693437
noncomputable def c1479tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c40cf1300f0c031003c43330cccc33030000c0303000cc0003c
noncomputable def c1479tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc38f0030c03b300e0cc380ccd3333400cd0c037300d303373032
noncomputable def c1479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c1479tl c1479tr
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1479t⟩
theorem c1479tl_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tl.values = true := by
  decide +kernel
theorem c1479tr_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tr.values = true := by
  decide +kernel
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c1479tl c1479tr (by decide +kernel) c1479tl_closed c1479tr_closed
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 456693457
noncomputable def c1480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00fc32303bc0dc3c4c0d30cbc31c0c4c3130f003000f303cf0f00f1
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1480t⟩
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  decide +kernel
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 456693477
noncomputable def c1481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc0d30c8c0ec0c40f100c003cc0f30f1
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1481t⟩
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  decide +kernel
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 456693497
noncomputable def c1482tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c4000d303c4c031003c40cf1000f03330cccc33030000c0303000cc0c03c
noncomputable def c1482tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc00cf003ccc3b300e0cc383003cc0c80ccd3333400cd0c037300d30334300e
noncomputable def c1482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c1482tl c1482tr
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1482t⟩
theorem c1482tl_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tl.values = true := by
  decide +kernel
theorem c1482tr_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tr.values = true := by
  decide +kernel
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c1482tl c1482tr (by decide +kernel) c1482tl_closed c1482tr_closed
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 456693537
noncomputable def c1483tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9aa7ab332a26a9a2ccca82aa7ab332a00550116794000000006000003f3018000010cc0600aa9a2ccca8
noncomputable def c1483tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2aa6fcc32a26a9b330ca8000afcc32a0002b330ca8000bab3f2a0aa9eacfca89aa7ab3f2a0aa9b330ca8
noncomputable def c1483tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 707591336) c1483tlll c1483tllr
noncomputable def c1483tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1980ca0405500002810000000ca0405503567cc000b0cc32a0aa9c330ca89aa70cc32a153503567cc
noncomputable def c1483tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x54d56666705535035663d0155666670553503569b100019866054aa28008b1d54d4045a6c5535011663d
noncomputable def c1483tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94345237) c1483tlrl c1483tlrr
noncomputable def c1483tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656906185896) c1483tll c1483tlr
noncomputable def c1483trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x155986613405559f984d54d567e6134055599984d54d567e670405566199c154d59866705535599984d
noncomputable def c1483trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9aa60022b68002bf3050e000b0cc1438002800050e2aa6006ad566a9801ab552a8a0000e08002b33050e
noncomputable def c1483trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457443149901) c1483trll c1483trlr
noncomputable def c1483trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9aa7ab3d59a6a9a2cf5662aa7ab3d59a6a9eacc5662aa68b3159a6a9a2cc5662aa7ab31598aa9a2cf566
noncomputable def c1483trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x54ea00035ad453800040354ea000348caa9c3305669aa6ccc1598aa9bf305669aa6fcc159a6a9c330566
noncomputable def c1483trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732748252518) c1483trrl c1483trrr
noncomputable def c1483tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656840035034) c1483trl c1483trr
noncomputable def c1483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22911359425) c1483tl c1483tr
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x6b30cd9f9b3320d5808b43307e60ccc3567a2cfd5988b300040000), (unpackWindows 7 3 5 0x1354caa9aa6a015455140028000), c1483t⟩
theorem c1483tlll_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tlll.values = true := by
  decide +kernel
theorem c1483tllr_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tllr.values = true := by
  decide +kernel
theorem c1483tll_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 707591336) c1483tlll c1483tllr (by decide +kernel) c1483tlll_closed c1483tllr_closed
theorem c1483tlrl_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tlrl.values = true := by
  decide +kernel
theorem c1483tlrr_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tlrr.values = true := by
  decide +kernel
theorem c1483tlr_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94345237) c1483tlrl c1483tlrr (by decide +kernel) c1483tlrl_closed c1483tlrr_closed
theorem c1483tl_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656906185896) c1483tll c1483tlr (by decide +kernel) c1483tll_closed c1483tlr_closed
theorem c1483trll_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483trll.values = true := by
  decide +kernel
theorem c1483trlr_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483trlr.values = true := by
  decide +kernel
theorem c1483trl_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457443149901) c1483trll c1483trlr (by decide +kernel) c1483trll_closed c1483trlr_closed
theorem c1483trrl_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483trrl.values = true := by
  decide +kernel
theorem c1483trrr_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483trrr.values = true := by
  decide +kernel
theorem c1483trr_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732748252518) c1483trrl c1483trrr (by decide +kernel) c1483trrl_closed c1483trrr_closed
theorem c1483tr_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656840035034) c1483trl c1483trr (by decide +kernel) c1483trl_closed c1483trr_closed
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22911359425) c1483tl c1483tr (by decide +kernel) c1483tl_closed c1483tr_closed
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 456693557
noncomputable def c1484tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f1f00c400f10c3c7c03c000c0003c300f0c031
noncomputable def c1484tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c00cf00efc03b3032fc3c4300dcc034300e
noncomputable def c1484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c1484tl c1484tr
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c1484t⟩
theorem c1484tl_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tl.values = true := by
  decide +kernel
theorem c1484tr_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tr.values = true := by
  decide +kernel
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c1484tl c1484tr (by decide +kernel) c1484tl_closed c1484tr_closed
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
