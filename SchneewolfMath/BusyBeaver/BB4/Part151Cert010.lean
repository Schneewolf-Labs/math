import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c753M : Machine 4 := unpackMachine4 21632740677
noncomputable def c753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f7cf000c3c3033c0c3c
noncomputable def c753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcc2c0cfc020ff4ffdfff4cc2
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c753t⟩
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tl.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tr.values = true := by
  decide +kernel
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 25491844677
noncomputable def c754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff083cef30bf023308fc203c4f3cfcf0c3c00c03300cf3c02
noncomputable def c754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03f3fcfff3ccfccf3f3cf333ff3b033c3cf3f3
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c754t⟩
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tl.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tr.values = true := by
  decide +kernel
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 25523844677
noncomputable def c755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1f008ffcfff00f133f3cfc00c03f030f03fc
noncomputable def c755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3c0ffffec0cccf3f3f83fef30bc3e33f8ffe
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c755t⟩
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tl.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tr.values = true := by
  decide +kernel
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 3776652677
noncomputable def c756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fcf3c0cccf30f3cc0203370cd03c403000f0c3cc3c7c02
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c756t⟩
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  decide +kernel
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 3776660677
noncomputable def c757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370f1003403100c0c3030f00f1
noncomputable def c757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fcf3f00b03333cc3cf
noncomputable def c757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c757tl c757tr
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c757t⟩
theorem c757tl_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tl.values = true := by
  decide +kernel
theorem c757tr_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tr.values = true := by
  decide +kernel
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c757tl c757tr (by decide +kernel) c757tl_closed c757tr_closed
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 3776676677
noncomputable def c758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f1033403100c0c3030f00f1
noncomputable def c758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3c00fc0cccf3f3cc3cf
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c758t⟩
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tl.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tr.values = true := by
  decide +kernel
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 3776692677
noncomputable def c759tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c33cc0cf0c33c0c0f0f330fccc0033c0ccc0c330f0cc00330000c03030c0cc33330
noncomputable def c759tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcd3f3c7fcf10f3c4ccf1f33c73cf1033c400f1c03c7f33ccccf0f33cc00c70cf1
noncomputable def c759tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c759tll c759tlr
noncomputable def c759trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0c2cc308f0c23c008fccdff33430c20f334cccdf33340ccd30337c0cdc33373ccd
noncomputable def c759trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3ff3cf0cf3cc30ff0c3f33cf3003cf0f3fc3cffcc2cf308fcc2f00cfc00f
noncomputable def c759tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c759trl c759trr
noncomputable def c759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c759tl c759tr
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c759t⟩
theorem c759tll_closed : every (GhostNGram.checkLocal c759M c759S 2) c759tll.values = true := by
  decide +kernel
theorem c759tlr_closed : every (GhostNGram.checkLocal c759M c759S 2) c759tlr.values = true := by
  decide +kernel
theorem c759tl_closed : every (GhostNGram.checkLocal c759M c759S 2) c759tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c759tll c759tlr (by decide +kernel) c759tll_closed c759tlr_closed
theorem c759trl_closed : every (GhostNGram.checkLocal c759M c759S 2) c759trl.values = true := by
  decide +kernel
theorem c759trr_closed : every (GhostNGram.checkLocal c759M c759S 2) c759trr.values = true := by
  decide +kernel
theorem c759tr_closed : every (GhostNGram.checkLocal c759M c759S 2) c759tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c759trl c759trr (by decide +kernel) c759trl_closed c759trr_closed
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 2) c759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c759tl c759tr (by decide +kernel) c759tl_closed c759tr_closed
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 3776732677
noncomputable def c760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3ccf3f3cf3cff0080fdc3f40f100c0c3cc3c7033
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c760t⟩
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  decide +kernel
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 3776740677
noncomputable def c761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4c3df0f40fdf0c40f100c3c3030f30f1
noncomputable def c761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3ccf3f3f7c02c0cfcf3
noncomputable def c761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c761tl c761tr
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c761t⟩
theorem c761tl_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tl.values = true := by
  decide +kernel
theorem c761tr_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tr.values = true := by
  decide +kernel
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c761tl c761tr (by decide +kernel) c761tl_closed c761tr_closed
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 3776756677
noncomputable def c762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f703100c0c3030f00f1
noncomputable def c762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3cc0fc0cccf3f3cc3cf
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c762t⟩
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tl.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tr.values = true := by
  decide +kernel
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 3776788677
noncomputable def c763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c20f0bc0203f70fd03080f1c3c4c3c00c0c3000c403d
noncomputable def c763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3fcf3003f0333f0bfc233cc0cf
noncomputable def c763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c763tl c763tr
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c763t⟩
theorem c763tl_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tl.values = true := by
  decide +kernel
theorem c763tr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tr.values = true := by
  decide +kernel
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c763tl c763tr (by decide +kernel) c763tl_closed c763tr_closed
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 5091844677
noncomputable def c764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3ccf3f3cf3cfc3fbc0203f80f100c0c3cc3c7033
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c764t⟩
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  decide +kernel
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 8896652677
noncomputable def c765tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3f3000f303c0cc333000c0c30f0c0f30
noncomputable def c765tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337cf103370cd03c70f1ccf0f3cfcf0cf1
noncomputable def c765tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c765tll c765tlr
noncomputable def c765trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f333cffc2c0cf333330bcc2f008f02fc08fc2
noncomputable def c765trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc03f30fcfccff3ffcf0cf
noncomputable def c765tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c765trl c765trr
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c765t⟩
theorem c765tll_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tll.values = true := by
  decide +kernel
theorem c765tlr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tlr.values = true := by
  decide +kernel
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c765tll c765tlr (by decide +kernel) c765tll_closed c765tlr_closed
theorem c765trl_closed : every (GhostNGram.checkLocal c765M c765S 1) c765trl.values = true := by
  decide +kernel
theorem c765trr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765trr.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c765trl c765trr (by decide +kernel) c765trl_closed c765trr_closed
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 8896660677
noncomputable def c766t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cf0cf3fc0333c00833c23c3cc00f100c34303c000c0333003cf00ccd
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 3 3 2 0xf0c0), c766t⟩
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 2) c766t.values = true := by
  decide +kernel
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 8896676677
noncomputable def c767tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cfcc0c3c0cf033000c0c30f0c0f30
noncomputable def c767tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30bf02330bccd03c40cd3337c02
noncomputable def c767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c767tll c767tlr
noncomputable def c767trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cf3f33fcf0f3ff0b033cccccf3
noncomputable def c767trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cfc03c30fcc3c3cf
noncomputable def c767tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c767trl c767trr
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c767t⟩
theorem c767tll_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tll.values = true := by
  decide +kernel
theorem c767tlr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tlr.values = true := by
  decide +kernel
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c767tll c767tlr (by decide +kernel) c767tll_closed c767tlr_closed
theorem c767trl_closed : every (GhostNGram.checkLocal c767M c767S 1) c767trl.values = true := by
  decide +kernel
theorem c767trr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767trr.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c767trl c767trr (by decide +kernel) c767trl_closed c767trr_closed
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 8896692677
noncomputable def c768tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f3030f033000c0c30f0c0f30
noncomputable def c768tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330bc02fc08ccdfcf00f10337ccd
noncomputable def c768tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c768tll c768tlr
noncomputable def c768trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcccf3f3cf3333f0bfc2c0cf0f3
noncomputable def c768trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cfffcf00fcc3c3cf
noncomputable def c768tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c768trl c768trr
noncomputable def c768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c768tl c768tr
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c768t⟩
theorem c768tll_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tll.values = true := by
  decide +kernel
theorem c768tlr_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tlr.values = true := by
  decide +kernel
theorem c768tl_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c768tll c768tlr (by decide +kernel) c768tll_closed c768tlr_closed
theorem c768trl_closed : every (GhostNGram.checkLocal c768M c768S 1) c768trl.values = true := by
  decide +kernel
theorem c768trr_closed : every (GhostNGram.checkLocal c768M c768S 1) c768trr.values = true := by
  decide +kernel
theorem c768tr_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c768trl c768trr (by decide +kernel) c768trl_closed c768trr_closed
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c768tl c768tr (by decide +kernel) c768tl_closed c768tr_closed
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 8896700677
noncomputable def c769tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c3cf0cf03fc0c3c0cc0f3000c0c30f0c3f30
noncomputable def c769tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd333430d3c37f0d0034c0d00c433103c7c0d
noncomputable def c769tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c769tll c769tlr
noncomputable def c769trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f333cffc2c0cf333330bcc20f37c02fc08fc2
noncomputable def c769trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc03f30fcfccff3ffcf0cf
noncomputable def c769tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c769trl c769trr
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c769t⟩
theorem c769tll_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tll.values = true := by
  decide +kernel
theorem c769tlr_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tlr.values = true := by
  decide +kernel
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c769tll c769tlr (by decide +kernel) c769tll_closed c769tlr_closed
theorem c769trl_closed : every (GhostNGram.checkLocal c769M c769S 1) c769trl.values = true := by
  decide +kernel
theorem c769trr_closed : every (GhostNGram.checkLocal c769M c769S 1) c769trr.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c769trl c769trr (by decide +kernel) c769trl_closed c769trr_closed
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 8896708677
noncomputable def c770tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c20ff080ccd3c00803020c0f00f3c000c033300fcc000f1
noncomputable def c770tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3ccccf30f3c33cf00fcc0ff3003ccf0f3033ccc0cf
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c770t⟩
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tl.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tr.values = true := by
  decide +kernel
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 2) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 8896716677
noncomputable def c771tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c3cf003c30f3c3c0cc0f3000c0c30f0c3f30
noncomputable def c771tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf308f02fc08cc2f334c0203c40cd3337c02
noncomputable def c771tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c771tll c771tlr
noncomputable def c771trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fcccf3f3cc3f3cccc0f3ff0b0330ccf0f3
noncomputable def c771trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf3c3ff0fc03c30fcc3f0cf
noncomputable def c771tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c771trl c771trr
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c771t⟩
theorem c771tll_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tll.values = true := by
  decide +kernel
theorem c771tlr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tlr.values = true := by
  decide +kernel
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c771tll c771tlr (by decide +kernel) c771tll_closed c771tlr_closed
theorem c771trl_closed : every (GhostNGram.checkLocal c771M c771S 1) c771trl.values = true := by
  decide +kernel
theorem c771trr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771trr.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c771trl c771trr (by decide +kernel) c771trl_closed c771trr_closed
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 8896732677
noncomputable def c772tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfcc0c3cf0f033000c0c30f0c0f30
noncomputable def c772tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330bc02fc08cfdfcf00f103f7cfd
noncomputable def c772tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c772tll c772tlr
noncomputable def c772trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcccf3f3cf3333f0bfc2c0cf0f3
noncomputable def c772trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cfffcf00fcc3c3cf
noncomputable def c772tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c772trl c772trr
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c772t⟩
theorem c772tll_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tll.values = true := by
  decide +kernel
theorem c772tlr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tlr.values = true := by
  decide +kernel
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c772tll c772tlr (by decide +kernel) c772tll_closed c772tlr_closed
theorem c772trl_closed : every (GhostNGram.checkLocal c772M c772S 1) c772trl.values = true := by
  decide +kernel
theorem c772trr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772trr.values = true := by
  decide +kernel
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c772trl c772trr (by decide +kernel) c772trl_closed c772trr_closed
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 8896740677
noncomputable def c773tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccf4333d3ccf4f0f1ffcf000f1fc3c43f3cfc0f00f3cfccc000300ccc0f3300c0f0ff3c
noncomputable def c773tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf3c33cf3cf3cc0cf3c3cff0f3f033ff3c20cf08f3c23c0083cfd3f3f7fcfdfc00bc033
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c773t⟩
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tl.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tr.values = true := by
  decide +kernel
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 2) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 8896756677
noncomputable def c774tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf003c30f3c3c0cc0f3000c0c30f0c3f30
noncomputable def c774tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330bc023c0bf0233f7cfdfcf00f103f4c02
noncomputable def c774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c774tll c774tlr
noncomputable def c774trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfcf3cfccff3cccf0f33f0bfc2c0cccf3
noncomputable def c774trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf3c3ff0f303fc0fcc3f0cf
noncomputable def c774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c774trl c774trr
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c774t⟩
theorem c774tll_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tll.values = true := by
  decide +kernel
theorem c774tlr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tlr.values = true := by
  decide +kernel
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c774tll c774tlr (by decide +kernel) c774tll_closed c774tlr_closed
theorem c774trl_closed : every (GhostNGram.checkLocal c774M c774S 1) c774trl.values = true := by
  decide +kernel
theorem c774trr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774trr.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c774trl c774trr (by decide +kernel) c774trl_closed c774trr_closed
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 8896796677
noncomputable def c775tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cfcc0c3c0cf033000c0c30f0c0f30
noncomputable def c775tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30bf02330bcfd03c40fd33f7c02
noncomputable def c775tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c775tll c775tlr
noncomputable def c775trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfcf30fcf0f3ff0b033cccccf3
noncomputable def c775trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cfffcf00fcc3c3cf
noncomputable def c775tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c775trl c775trr
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c775t⟩
theorem c775tll_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tll.values = true := by
  decide +kernel
theorem c775tlr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tlr.values = true := by
  decide +kernel
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c775tll c775tlr (by decide +kernel) c775tll_closed c775tlr_closed
theorem c775trl_closed : every (GhostNGram.checkLocal c775M c775S 1) c775trl.values = true := by
  decide +kernel
theorem c775trr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775trr.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c775trl c775trr (by decide +kernel) c775trl_closed c775trr_closed
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 10176692677
noncomputable def c776tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f033cffc003c30f0cf0f3c033000c3c30fcc0ff0
noncomputable def c776tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccd0c34f0dfc34f31fcc7c31fcf0c310cc40f1
noncomputable def c776tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c776tll c776tlr
noncomputable def c776trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf333f308fc2ff08f02fc08c023f37fcdf008cc2
noncomputable def c776trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3fff3c03f3f333cfcf33fcf30f
noncomputable def c776tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c776trl c776trr
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c776t⟩
theorem c776tll_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tll.values = true := by
  decide +kernel
theorem c776tlr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tlr.values = true := by
  decide +kernel
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c776tll c776tlr (by decide +kernel) c776tll_closed c776tlr_closed
theorem c776trl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776trl.values = true := by
  decide +kernel
theorem c776trr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776trr.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c776trl c776trr (by decide +kernel) c776trl_closed c776trr_closed
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 10176708677
noncomputable def c777t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30cf3c0cf303cccf0f300fccf0020300800f1000c0303c03c37c033
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c777t⟩
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 2) c777t.values = true := by
  decide +kernel
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 10176788677
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3d033f40f31030c40331003c433f00ffc030f0000c03f300f3c0303c
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf03f3c0ccf03c3c00cf00f3c0fc2f00cc0cc203ff4f00200f08f0f3
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 2) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 11475844677
noncomputable def c779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3830e3c3bcc23c0bf02ff0bc0203c4c02f0f003000f0c3c3cf0302
noncomputable def c779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0cfc03f30f0f3cff30fcf3f333cf33303cf0f3f3cfff3
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c779t⟩
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tl.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tr.values = true := by
  decide +kernel
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 11507844677
noncomputable def c780tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cfc3ff3ffc3cf00fc00c00f030f0cfc
noncomputable def c780tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfbfc230fbc3e3c0bf02300bc020c0bcc2
noncomputable def c780tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c780tll c780tlr
noncomputable def c780trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0f333cfcf3c0cf333fcfbcfefff80f3
noncomputable def c780trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3f30f3fcfff3c03f0cf
noncomputable def c780tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c780trl c780trr
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c780t⟩
theorem c780tll_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tll.values = true := by
  decide +kernel
theorem c780tlr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tlr.values = true := by
  decide +kernel
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c780tll c780tlr (by decide +kernel) c780tll_closed c780tlr_closed
theorem c780trl_closed : every (GhostNGram.checkLocal c780M c780S 1) c780trl.values = true := by
  decide +kernel
theorem c780trr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780trr.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c780trl c780trr (by decide +kernel) c780trl_closed c780trr_closed
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 11511044677
noncomputable def c781tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffc203cf8f3023fc08f3c2003c40cf1000c0303c0fcf0f002
noncomputable def c781tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cfcf0ff3fc0cff0f3c33cf3cfcfcff3f03ccf0f3f0fccfff3
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c781t⟩
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tl.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tr.values = true := by
  decide +kernel
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 2) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 15299844677
noncomputable def c782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7cfc03c7c3c00c303030f0cfc
noncomputable def c782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccf3f00bc0ec0cfcf3
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c782t⟩
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tl.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tr.values = true := by
  decide +kernel
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 15306244677
noncomputable def c783tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7ffc03c7cfc00c0c3c33f0ffc
noncomputable def c783tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3380cec33b00ec00bc02003bc0e
noncomputable def c783tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c783tll c783tlr
noncomputable def c783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffff3cfccff30fffcf3c3cccf3c0cf3ceff3803303cc3f3
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c783t⟩
theorem c783tll_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tll.values = true := by
  decide +kernel
theorem c783tlr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tlr.values = true := by
  decide +kernel
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c783tll c783tlr (by decide +kernel) c783tll_closed c783tlr_closed
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tr.values = true := by
  decide +kernel
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 15309444677
noncomputable def c784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcf3c0cccf30ffc0f1f008cfc00c0c3cf3f3c0e
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c784t⟩
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  decide +kernel
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 15315844677
noncomputable def c785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3cf03333cc3fff00bcfc03c7c3c00c0c3c33f3c0e
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c785t⟩
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  decide +kernel
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 15322244677
noncomputable def c786tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc038f0020003800f1000c0303c3c3f00002
noncomputable def c786tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc03f303fcc00f3fc0380033f00ccf0f3
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c786t⟩
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tl.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tr.values = true := by
  decide +kernel
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 2) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 15338244677
noncomputable def c787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcf3c0cccf30ffc0f1f008cfc00c0c3cf3f3c3e
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c787t⟩
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  decide +kernel
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 15341444677
noncomputable def c788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f80f1f008cfc00c0c3cf0f3cfc
noncomputable def c788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cccf3f3cfcff
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c788t⟩
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tl.values = true := by
  decide +kernel
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tr.values = true := by
  decide +kernel
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 15347844677
noncomputable def c789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcf3c0cccf30ffc0f1f008cfc00c0c3cf3f3c3e
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c789t⟩
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  decide +kernel
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 15354244677
noncomputable def c790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e33f80f1f0083c2f3f0ffc00c0c3c33f3ffc
noncomputable def c790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc0ff0ffcfffc0cccf30ff8ffefffbcf3
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c790t⟩
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tl.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tr.values = true := by
  decide +kernel
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 15357444677
noncomputable def c791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff33cfcf3f3ffc3e03c7c0233f003030f3c3cf3f3033
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c791t⟩
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  decide +kernel
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 16576652677
noncomputable def c792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcf3c0cccf30ffcc023337ccd03c4030c0f0c3cc3c7c02
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c792t⟩
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  decide +kernel
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 16576660677
noncomputable def c793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33400dc0340cd00c40f100c0c3030f30f1
noncomputable def c793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccf3f337c02c0cfcf3
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c793t⟩
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tl.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tr.values = true := by
  decide +kernel
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 16576676677
noncomputable def c794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13334c3100c3c3030f00f1
noncomputable def c794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff03fc0cccf3f3cc3ff
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c794t⟩
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tl.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tr.values = true := by
  decide +kernel
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 16576692677
noncomputable def c795tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f13337f3c30c40f10cf333c00c3c3030f0f3c
noncomputable def c795tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffff03f0fff3ffc0cccf3f008cc2f30bcf3
noncomputable def c795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c795tl c795tr
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c795t⟩
theorem c795tl_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tl.values = true := by
  decide +kernel
theorem c795tr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tr.values = true := by
  decide +kernel
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c795tl c795tr (by decide +kernel) c795tl_closed c795tr_closed
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 16576716677
noncomputable def c796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f3c4ccdf3340f100c0c3cf0f0cf1
noncomputable def c796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcf3f33cfcf30cfff3f
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c796t⟩
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tl.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tr.values = true := by
  decide +kernel
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 16576732677
noncomputable def c797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcf3c0cccf30ffccfdf3f7c3c00c0c3c03c7c02
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c797t⟩
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  decide +kernel
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 16576740677
noncomputable def c798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33cfc02c0cfcf333f40f1f0f4c3c00c3c30f0c7cfd
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c798t⟩
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  decide +kernel
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 16576756677
noncomputable def c799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff3cf03333cfc3ff3f40f133f4c3c00c3c30f0c7c02
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c799t⟩
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  decide +kernel
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 17891844677
noncomputable def c800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcf3c0cccf30fffc0233fbc3c00c0c3c03c7cfe
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c800t⟩
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  decide +kernel
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 21699844677
noncomputable def c801tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f1ffff000f1cfff3cffc0fff0fffc03ff0c0fcf03f0303c000c0c0303c0f0cffc
noncomputable def c801tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffff3ff0cffcf0f3fc3cf33fffcf3b33ce3cf3b300e3c00bf0020cf3bc033
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c801t⟩
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tl.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tr.values = true := by
  decide +kernel
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 2) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 21706244677
noncomputable def c802tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x558000302000139b5e5000000032810001368ca04002ce6d58c000000006000004e6d180000a0001630000262d794
noncomputable def c802tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x294a0009a46001f19cecd8055ce73b36001f39cecd80078131b36b5280000c0a94a0000a267da80002898055c673b36
noncomputable def c802tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2837362770690) c802tlll c802tllr
noncomputable def c802tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f6a2633a4ea52898ce93ad4a2633a4e5da898ce93976a0131a4e03ec002691a94a0131a4eb52804c6939f6a0131a4e
noncomputable def c802tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa52939ce938abb4673a4e03ed19ce93976a4673a4e03ec98ce93a94a4673a4eb52919ce939f6a4673a4e
noncomputable def c802tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737432255054) c802tlrl c802tlrr
noncomputable def c802tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3112240716358) c802tll c802tlr
noncomputable def c802trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d4a000989ba50c000120c055800989ba528002626c0fb4e73a4e5da939ce939f6a4e73a4e2aed39ce938ab30000483
noncomputable def c802trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x176a26339d37da804c674e94a26339d3b52898ce74ed4a01319d3000b39cdabc0004e736bfa52804c674d76a01319d3
noncomputable def c802trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672339631) c802trll c802trlr
noncomputable def c802trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x294a4e739d37da919ce74cabb46739d303ed19ce74ed4a46739d32aec98ce74c0fb26339d3a52919ce74d76a46739d3
noncomputable def c802trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f39ce76c007c6739db015739ce76c0fb4e739d35da939ce74df6a4e739d32aed39ce74c055c6739db
noncomputable def c802trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3112322939347) c802trrl c802trrr
noncomputable def c802tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2158797994451) c802trl c802trr
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3112322939470) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x139ce339a633026339b40048000), (unpackWindows 10 3 5 0xfb15767da8bb52d4a5294001e02ac0028000), c802t⟩
theorem c802tlll_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tlll.values = true := by
  decide +kernel
theorem c802tllr_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tllr.values = true := by
  decide +kernel
theorem c802tll_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2837362770690) c802tlll c802tllr (by decide +kernel) c802tlll_closed c802tllr_closed
theorem c802tlrl_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tlrl.values = true := by
  decide +kernel
theorem c802tlrr_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tlrr.values = true := by
  decide +kernel
theorem c802tlr_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737432255054) c802tlrl c802tlrr (by decide +kernel) c802tlrl_closed c802tlrr_closed
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3112240716358) c802tll c802tlr (by decide +kernel) c802tll_closed c802tlr_closed
theorem c802trll_closed : every (GhostNGram.checkLocal c802M c802S 2) c802trll.values = true := by
  decide +kernel
theorem c802trlr_closed : every (GhostNGram.checkLocal c802M c802S 2) c802trlr.values = true := by
  decide +kernel
theorem c802trl_closed : every (GhostNGram.checkLocal c802M c802S 2) c802trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672339631) c802trll c802trlr (by decide +kernel) c802trll_closed c802trlr_closed
theorem c802trrl_closed : every (GhostNGram.checkLocal c802M c802S 2) c802trrl.values = true := by
  decide +kernel
theorem c802trrr_closed : every (GhostNGram.checkLocal c802M c802S 2) c802trrr.values = true := by
  decide +kernel
theorem c802trr_closed : every (GhostNGram.checkLocal c802M c802S 2) c802trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3112322939347) c802trrl c802trrr (by decide +kernel) c802trrl_closed c802trrr_closed
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2158797994451) c802trl c802trr (by decide +kernel) c802trl_closed c802trr_closed
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 2) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3112322939470) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 21722244677
noncomputable def c803t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcffc03f303fccf0f3f00cc0f33033cc33ce030080f0e003c400300c0f00ffc3c0083fce
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c803t⟩
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 2) c803t.values = true := by
  decide +kernel
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 21725444677
noncomputable def c804tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3f000fc0c3f0303c000c000f0033c03c3c
noncomputable def c804tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf038300e3c038fc02003c403f13c008ff02
noncomputable def c804tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c804tll c804tlr
noncomputable def c804trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3cfcf333c3cfc0333fc3833ce0ff3bcc33
noncomputable def c804trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc0f3f0cffc303ff3fccfff3000fc3c3f
noncomputable def c804tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246771) c804trl c804trr
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64526) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c804t⟩
theorem c804tll_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tll.values = true := by
  decide +kernel
theorem c804tlr_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tlr.values = true := by
  decide +kernel
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c804tll c804tlr (by decide +kernel) c804tll_closed c804tlr_closed
theorem c804trl_closed : every (GhostNGram.checkLocal c804M c804S 2) c804trl.values = true := by
  decide +kernel
theorem c804trr_closed : every (GhostNGram.checkLocal c804M c804S 2) c804trr.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246771) c804trl c804trr (by decide +kernel) c804trl_closed c804trr_closed
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 2) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64526) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 21738244677
noncomputable def c805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00bffc03c43f133f03fc00c03f030f0ffc
noncomputable def c805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcf30ffcffffffb03333fbcfe3ff8cf3
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c805t⟩
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tl.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tr.values = true := by
  decide +kernel
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 21741444677
noncomputable def c806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3e33f83f1fff00f1f00bcfc0ff0c3c00c03f033f0ffc
noncomputable def c806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffccf3f3cf0333ffbffef0cfc3f
noncomputable def c806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c806tl c806tr
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c806t⟩
theorem c806tl_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tl.values = true := by
  decide +kernel
theorem c806tr_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tr.values = true := by
  decide +kernel
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c806tl c806tr (by decide +kernel) c806tl_closed c806tr_closed
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 21747844677
noncomputable def c807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1f008ffcfff00f133f3cfc00c03f030f03fc
noncomputable def c807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcf30ffcffffffb03333fbcfe3ff8cf3
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c807t⟩
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tl.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tr.values = true := by
  decide +kernel
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 21754244677
noncomputable def c808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0bc3e03c43f1f0083fc3ff0c3c00c03f033f3ffc
noncomputable def c808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcf303fc3fffffb033f3f83fe3ff8cf3
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c808t⟩
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tl.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tr.values = true := by
  decide +kernel
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 21757444677
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c02f0fbffc03c43f133f03fc00c03f030f0ffc
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ffc0cccf3f3f8ffefffbcf3
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 22976660677
noncomputable def c810t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f30cffcf00200f340fcdf00cc00f100034303c000c03030000c400cd
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c810t⟩
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 2) c810t.values = true := by
  decide +kernel
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 22976700677
noncomputable def c811t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f30cffc0fcd3c00bc0330c0f00f31000c033f00ffc000f1
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c811t⟩
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 2) c811t.values = true := by
  decide +kernel
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 22976708677
noncomputable def c812t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30cfffc0333c3cc03f303f34f002000c0303c003c40f02
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c812t⟩
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 2) c812t.values = true := by
  decide +kernel
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 22976716677
noncomputable def c813t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc33ff3c3cc0cf300fccf002f00cc00f1000c0303c03f340f33
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c813t⟩
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 2) c813t.values = true := by
  decide +kernel
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 22976740677
noncomputable def c814tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fdfcff4f0fdfc3f433fdfc0c400f1000c3f0300c0f3f03d
noncomputable def c814tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffff0f30cffcf3ff3c00bc0330fff4fffdffff4f0f3
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c814t⟩
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tl.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tr.values = true := by
  decide +kernel
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 2) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 22976756677
noncomputable def c815t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfffc0333c3cc0ffd000c0303c003c4f002
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c815t⟩
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 2) c815t.values = true := by
  decide +kernel
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 22976796677
noncomputable def c816t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fff00ccf0f303fcc0ffd000c0303c003c4f002
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c816t⟩
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 2) c816t.values = true := by
  decide +kernel
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 24275844677
noncomputable def c817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3bfc20f383c2330bcc23f0bc02fcf00f10cf00300cc0c3c3cf3f02
noncomputable def c817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fff0ffccfc0ff0fffff3cfccff333cf033cccf0f3f3cf03f
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c817t⟩
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tl.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tr.values = true := by
  decide +kernel
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 24291844677
noncomputable def c818tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f800f13c00bf0020cff0f3fc000c0303cfc0f3f3fc
noncomputable def c818tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffff0f30cffcf3ffffffbc03303ff83ffe3fff8f0f3
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c818t⟩
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tl.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tr.values = true := by
  decide +kernel
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 2) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 24307844677
noncomputable def c819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0083c2fff00f10fc7cfc0ff0c3c00c03f033f0ffc
noncomputable def c819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3cc0ff0fffffec0cc3fe33fbcfe3ff8cf3
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c819t⟩
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tl.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tr.values = true := by
  decide +kernel
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 541948677
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034c3103c4c3c00c0c30f0c0031
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f00e000fc023334002c00800e
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 1181948677
noncomputable def c821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cd3c34ccd03c43313cc4c0d3cf3cf030f3f3000c3c3033c0c31
noncomputable def c821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccf33c33b30e0338c33f3080c2c30b302c00bc02fc0b00e
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c821t⟩
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tl.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tr.values = true := by
  decide +kernel
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 445948677
noncomputable def c822tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0ff0ffc0c3cfcc0cf000c3c300cc3cf0
noncomputable def c822tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34f0d33343cd03c4c0d30c43313cc430d
noncomputable def c822tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c822tll c822tlr
noncomputable def c822trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0bcc20f0b3c2030b0c2f00b302fc08cc2
noncomputable def c822trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3cff8cc30f0f0fec0fb33e03f83fe
noncomputable def c822tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c822trl c822trr
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c822t⟩
theorem c822tll_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tll.values = true := by
  decide +kernel
theorem c822tlr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tlr.values = true := by
  decide +kernel
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c822tll c822tlr (by decide +kernel) c822tll_closed c822tlr_closed
theorem c822trl_closed : every (GhostNGram.checkLocal c822M c822S 1) c822trl.values = true := by
  decide +kernel
theorem c822trr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822trr.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c822trl c822trr (by decide +kernel) c822trl_closed c822trr_closed
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 573948677
noncomputable def c823tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cf3c3ff030f0f3000c0c30f0c3f30
noncomputable def c823tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f340cd3334c0d30c4f3103c4f0d
noncomputable def c823tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c823tll c823tlr
noncomputable def c823trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0bcc2cf0bf02f008302cc0b0c2
noncomputable def c823trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c0c3330f0fec0f833eccfb3fe
noncomputable def c823tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c823trl c823trr
noncomputable def c823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c823tl c823tr
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c823t⟩
theorem c823tll_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tll.values = true := by
  decide +kernel
theorem c823tlr_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tlr.values = true := by
  decide +kernel
theorem c823tl_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c823tll c823tlr (by decide +kernel) c823tll_closed c823tlr_closed
theorem c823trl_closed : every (GhostNGram.checkLocal c823M c823S 1) c823trl.values = true := by
  decide +kernel
theorem c823trr_closed : every (GhostNGram.checkLocal c823M c823S 1) c823trr.values = true := by
  decide +kernel
theorem c823tr_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c823trl c823trr (by decide +kernel) c823trl_closed c823trr_closed
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c823tl c823tr (by decide +kernel) c823tl_closed c823tr_closed
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 1213948677
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d30c433103c4ff000c3c3033c0c3c
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303f83fe33cc3c20f37002f00b03e
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 23169156677
noncomputable def c825tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331ffc0c3c00c7cf000c0c3033c0ff0
noncomputable def c825tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33430dcc3400d3cc40f1c3c4c0d
noncomputable def c825tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c825tll c825tlr
noncomputable def c825trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2c3083c2cf0bc020f373cd3f340c2
noncomputable def c825trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc03fc00c0c30f0c0ff
noncomputable def c825tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c825trl c825trr
noncomputable def c825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c825tl c825tr
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c825t⟩
theorem c825tll_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tll.values = true := by
  decide +kernel
theorem c825tlr_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tlr.values = true := by
  decide +kernel
theorem c825tl_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c825tll c825tlr (by decide +kernel) c825tll_closed c825tlr_closed
theorem c825trl_closed : every (GhostNGram.checkLocal c825M c825S 1) c825trl.values = true := by
  decide +kernel
theorem c825trr_closed : every (GhostNGram.checkLocal c825M c825S 1) c825trr.values = true := by
  decide +kernel
theorem c825tr_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c825trl c825trr (by decide +kernel) c825trl_closed c825trr_closed
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c825tl c825tr (by decide +kernel) c825tl_closed c825tr_closed
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 23425156677
noncomputable def c826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303433103c4ff000c0c3033c0c3c
noncomputable def c826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3c20f37c02030b003
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c826t⟩
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tl.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tr.values = true := by
  decide +kernel
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 24705156677
noncomputable def c827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d3cf00f13034f3000c0c300cc0c3c
noncomputable def c827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f030f0c300ff003f00bf02f30b303
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c827t⟩
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tl.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tr.values = true := by
  decide +kernel
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 12033156677
noncomputable def c828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00c00ff008002300800330340f10034c3c00c0c3000c40cd
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c828t⟩
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  decide +kernel
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 24833156677
noncomputable def c829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x23008f0d0034c0d0334f3c00c4f3000c0c3030f00f1
noncomputable def c829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33fcc0c0c3c30c003c00ff020c08f02f308303
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c829t⟩
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tl.values = true := by
  decide +kernel
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tr.values = true := by
  decide +kernel
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 10817156677
noncomputable def c830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c00f000bc02c00c0f13034c3c00c0c3000c40cd
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c830t⟩
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  decide +kernel
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 23617156677
noncomputable def c831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03ff00303083c2300c3cd03c4c0d30f003033c0ff00cc7c02
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c831t⟩
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  decide +kernel
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 23809156677
noncomputable def c832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc0cc0f3f00b30d3334cc230340f1c3c4c3c00c3c3030c430d
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c832t⟩
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  decide +kernel
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 8705156677
noncomputable def c833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340f13034f0d3fc0c3c00c033033c0f3c
noncomputable def c833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfc3cf3f3033f033fc0bcc2ff0b333
noncomputable def c833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c833tl c833tr
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c833t⟩
theorem c833tl_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tl.values = true := by
  decide +kernel
theorem c833tr_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tr.values = true := by
  decide +kernel
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c833tl c833tr (by decide +kernel) c833tl_closed c833tr_closed
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 9985156677
noncomputable def c834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3cdf00b0330cc40f100c0cf030f0c0d
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c834t⟩
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  decide +kernel
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 11265156677
noncomputable def c835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcd0f34c0d00c40f13c34ff030f0f3000c0c3033c0f3c
noncomputable def c835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c00fc3cf3f30c3ffc2c0cff02f008302f30b333
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c835t⟩
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tl.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tr.values = true := by
  decide +kernel
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 15105156677
noncomputable def c836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f37c02c0cc0f100c0cf030f0c0d
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c836t⟩
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  decide +kernel
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 16385156677
noncomputable def c837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f37c02c0cc0f100c0cf030f0c0d
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c837t⟩
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  decide +kernel
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 24065156677
noncomputable def c838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3c20f37c02c0cc33103c4ff000c0cf030f0c0d
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c838t⟩
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  decide +kernel
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 3713156677
noncomputable def c839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc340cd03c400d3034c3c00c4cf000c0c303fc0331
noncomputable def c839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c0f30fcc00f0f08033f0080c2330b033
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c839t⟩
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tl.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tr.values = true := by
  decide +kernel
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 8833156677
noncomputable def c840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdf00830d03c4c0d3c34c3c3cf0cf000c03303fc0331
noncomputable def c840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c3f303cf0f3cfcffc2c0cc3c2330bcc23f0b333
noncomputable def c840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c840tl c840tr
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c840t⟩
theorem c840tl_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tl.values = true := by
  decide +kernel
theorem c840tr_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tr.values = true := by
  decide +kernel
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c840tl c840tr (by decide +kernel) c840tl_closed c840tr_closed
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 12673156677
noncomputable def c841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc080c20f3430d3c37c0203c4f3c0cc4ff000c0cf030f0c0d
noncomputable def c841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c3f303cf0f3cfcf0330cccfc2f3083c2ff0b333
noncomputable def c841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c841tl c841tr
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c841t⟩
theorem c841tl_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tl.values = true := by
  decide +kernel
theorem c841tr_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tr.values = true := by
  decide +kernel
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c841tl c841tr (by decide +kernel) c841tl_closed c841tr_closed
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 16513156677
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc34c0d0c340f1ccc4f31c3c4c31ffc0c3cf3c0030f0c0cf03fc0331
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0fc0f30fcc0ffcf08cc20f08fcd0f373cdf00b033
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 25473156677
noncomputable def c843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc340f13034c3c00c0cf03fc0331
noncomputable def c843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303ff033f008cc20f080f3
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c843t⟩
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tl.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tr.values = true := by
  decide +kernel
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 3777156677
noncomputable def c844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3cff00b03333cc0f13034c3c00c0c3000c40cd
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c844t⟩
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  decide +kernel
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 8897156677
noncomputable def c845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f023034f0df008f3c00c033030f00f1
noncomputable def c845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3f33fcf0f3ff0b033cccccf3
noncomputable def c845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c845tl c845tr
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c845t⟩
theorem c845tl_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tl.values = true := by
  decide +kernel
theorem c845tr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tr.values = true := by
  decide +kernel
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c845tl c845tr (by decide +kernel) c845tl_closed c845tr_closed
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 11457156677
noncomputable def c846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xbc023034f0d0334f3c00c4f3000c0c3030f00f1
noncomputable def c846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c3cfcfccff3003f333c3cffc2fc0bcc2c0cccf3
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c846t⟩
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tl.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tr.values = true := by
  decide +kernel
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 16577156677
noncomputable def c847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff33cfc02c0cf03f30340f1c3c4c3c00c3c3030c4ccd
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c847t⟩
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  decide +kernel
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 24257156677
noncomputable def c848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ffc0cfc020f08cf3303433103c4ff000c0cf030f03cd
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c848t⟩
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  decide +kernel
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 1172677
noncomputable def c849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf008c0d30080f100c003c30f000d
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c849t⟩
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  decide +kernel
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 77988677
noncomputable def c850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f00800e03c403030f0c0d
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c850t⟩
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  decide +kernel
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 141988677
noncomputable def c851t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3800033c00800cd033340302003c40031030c43330000c030300c0f0300d
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c851t⟩
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 2) c851t.values = true := by
  decide +kernel
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 205988677
noncomputable def c852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3034f0d00c433103c4ff030f0f3000c0c3033c0f3c
noncomputable def c852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3030f0bfc2003bf02030bc020f340020c0bcc2
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c852t⟩
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tl.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tr.values = true := by
  decide +kernel
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 269988677
noncomputable def c853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f00800e03c403030f0c0d
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c853t⟩
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  decide +kernel
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 397988677
noncomputable def c854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f00800e03c403030f0c0d
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c854t⟩
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  decide +kernel
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 589988677
noncomputable def c855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f00800e03c403030f0c0d
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c855t⟩
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  decide +kernel
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 717988677
noncomputable def c856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3034f3c00c40f133c0ff000c0c303cc0c3c
noncomputable def c856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccffc200380330c0bf0203343cdf00bcc2
noncomputable def c856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c856tl c856tr
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c856t⟩
theorem c856tl_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tl.values = true := by
  decide +kernel
theorem c856tr_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tr.values = true := by
  decide +kernel
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c856tl c856tr (by decide +kernel) c856tl_closed c856tr_closed
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 781988677
noncomputable def c857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f3f00800e0c380f13034c3c00c3c3030c4ccd
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c857t⟩
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  decide +kernel
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 845988677
noncomputable def c858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d3c340f10034c0d30f0f3c00c0c303cc0031
noncomputable def c858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330ccccc2f30800e0c08f020008c02f00bf02
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c858t⟩
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tl.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tr.values = true := by
  decide +kernel
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 909988677
noncomputable def c859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33c0ccc33f03b00e3038033f008c0df0340f100c0c3cc3c400e
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c859t⟩
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  decide +kernel
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 1101988677
noncomputable def c860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x33f00800e03c403030f0c0d
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c860t⟩
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  decide +kernel
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 1229988677
noncomputable def c861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3003803303ccc0d00c0c3c03c7c02
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c861t⟩
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  decide +kernel
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 93988677
noncomputable def c862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f00800e03c403030f0c0d
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c862t⟩
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  decide +kernel
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 157988677
noncomputable def c863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc2ff0800ef0083023c340cd0f37f02
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c863t⟩
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tl.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tr.values = true := by
  decide +kernel
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 221988677
noncomputable def c864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303403103c4c3c00c0c303cc0f3c
noncomputable def c864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc200383020334002f00bf02
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c864t⟩
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tl.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tr.values = true := by
  decide +kernel
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 285988677
noncomputable def c865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f00800e03c403030f0c0d
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c865t⟩
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  decide +kernel
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 413988677
noncomputable def c866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f00800e03c403030f0c0d
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c866t⟩
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  decide +kernel
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 477988677
noncomputable def c867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc200383020337c02fc08c0d00c40f130f003030c0f303cf0f0d
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c867t⟩
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  decide +kernel
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 541988677
noncomputable def c868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303403103c4c3c00c0c303cc0f3c
noncomputable def c868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc200383020334002f00bf02
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c868t⟩
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tl.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tr.values = true := by
  decide +kernel
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 605988677
noncomputable def c869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f00800e03c403030f0c0d
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c869t⟩
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  decide +kernel
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 733988677
noncomputable def c870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcc200383020337c02fc08c0d00c40f130f003030c0f303cf0f0d
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c870t⟩
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  decide +kernel
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 797988677
noncomputable def c871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c30c4f31f3c3ff000c3c30fcc0c3c
noncomputable def c871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc2003830ef00bf023c34ccd3f37cc2
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c871t⟩
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tl.values = true := by
  decide +kernel
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tr.values = true := by
  decide +kernel
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 861988677
noncomputable def c872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c340f10034c0d30f0f3c00c0c303cc0031
noncomputable def c872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc0bcc200383020008c02f008f02
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c872t⟩
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tl.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tr.values = true := by
  decide +kernel
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 925988677
noncomputable def c873t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0cc00330c0ccf0330c034f002000c0303c003c4000e
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c873t⟩
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 2) c873t.values = true := by
  decide +kernel
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 1117988677
noncomputable def c874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x33f00800e03c403030f0c0d
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c874t⟩
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  decide +kernel
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 1181988677
noncomputable def c875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf13034f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc2ff0800e0c0bf0203343cdf0080c2
noncomputable def c875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c875tl c875tr
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c875t⟩
theorem c875tl_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tl.values = true := by
  decide +kernel
theorem c875tr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tr.values = true := by
  decide +kernel
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c875tl c875tr (by decide +kernel) c875tl_closed c875tr_closed
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 1245988677
noncomputable def c876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3003803303ccc0d00c0c3c03c7c02
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c876t⟩
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  decide +kernel
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 109988677
noncomputable def c877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03f0f8c0300fbc0df008c3ef3c40f133c4c3c00c3030f0f0c0d
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c877t⟩
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  decide +kernel
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 173988677
noncomputable def c878tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3c333300fcc33f300f0c33c30000c03030cc0c03330
noncomputable def c878tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc40c31330c4c3310f0f00031ccfc33ff00c0f0c031
noncomputable def c878tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c878tll c878tlr
noncomputable def c878trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x8cccd30f34cfcd00334c0cd0c0340c0d0f0340ccd
noncomputable def c878trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c033fc08003e0c00cf3023f00803020cc083f02
noncomputable def c878tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c878trl c878trr
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c878t⟩
theorem c878tll_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tll.values = true := by
  decide +kernel
theorem c878tlr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tlr.values = true := by
  decide +kernel
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c878tll c878tlr (by decide +kernel) c878tll_closed c878tlr_closed
theorem c878trl_closed : every (GhostNGram.checkLocal c878M c878S 2) c878trl.values = true := by
  decide +kernel
theorem c878trr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878trr.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c878trl c878trr (by decide +kernel) c878trl_closed c878trr_closed
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 2) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 237988677
noncomputable def c879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330f33e300f03ef00803e0cf8ccdc3c4c0d30c4030f0c0c3c03c7002
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c879t⟩
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  decide +kernel
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 301988677
noncomputable def c880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003300c03ec0f8003c3c4c0d00c0c3c03c7c02
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c880t⟩
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  decide +kernel
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 749988677
noncomputable def c881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00bc0d3337ccdf0f00f100c3c3030f0c0d
noncomputable def c881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccf3e30fbc3e0cfbf3e
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c881t⟩
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tl.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tr.values = true := by
  decide +kernel
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 813988677
noncomputable def c882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00bc0d3337ccdf0c40f100c3c3030f0c0d
noncomputable def c882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccf3e30fbc3e0cfbf3e
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c882t⟩
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tl.values = true := by
  decide +kernel
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tr.values = true := by
  decide +kernel
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 877988677
noncomputable def c883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33f00803e03c403030f0c0d
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c883t⟩
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  decide +kernel
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 941988677
noncomputable def c884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc03e30fbc3e3037c0d00c0c3c03c7c02
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c884t⟩
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  decide +kernel
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 1069988677
noncomputable def c885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc3330fbc0200fbc3e3037cfc03c40fc00c0c3c33f3c0d
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c885t⟩
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  decide +kernel
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 125988677
noncomputable def c886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303430d00c40f10034c3c0cf0f3000c0c3000f0f3c
noncomputable def c886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e030ff02330bcc2f00830203340023008f02
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c886t⟩
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tl.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tr.values = true := by
  decide +kernel
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 189988677
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d00c40f10034c3c00c0c303cc0f3c
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc0bcc200fbc023c340cd0008302
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 253988677
noncomputable def c888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f00803e03c403030f0c0d
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c888t⟩
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  decide +kernel
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 445988677
noncomputable def c889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf80c3f00bf02f3080f13034c3c00c03303cf0f0d
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c889t⟩
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  decide +kernel
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 509988677
noncomputable def c890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc2ff0803ef0083023c340cd0f37f02
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c890t⟩
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tl.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tr.values = true := by
  decide +kernel
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 573988677
noncomputable def c891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fcc200f83020337c02fc08c0d00c40f130f003030c0f303cf0f0d
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c891t⟩
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  decide +kernel
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 637988677
noncomputable def c892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303030c03efc0bcc2000cc0d3c34f3c00c0c3c03c7c02
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c892t⟩
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  decide +kernel
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 765988677
noncomputable def c893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf3f00803e03c403030f0c0d
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c893t⟩
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  decide +kernel
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 829988677
noncomputable def c894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf3f00803e03c403030f0c0d
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c894t⟩
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  decide +kernel
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 1213988677
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf13034f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3c2ff0803e0c0bf0203343cdf00bcc2
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 1277988677
noncomputable def c896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc03e03ccc0d00c0c3c03c7c02
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c896t⟩
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  decide +kernel
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 1281196677
noncomputable def c897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00800f03c403030f0c0d
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c897t⟩
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  decide +kernel
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 2689196677
noncomputable def c898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cdf00830300c40f100c0c3030f0c0d
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c898t⟩
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  decide +kernel
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 2753196677
noncomputable def c899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c20c0fc0203343cd03080f100c43313fc003030c0cf030f0c0d
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c899t⟩
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  decide +kernel
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 2817196677
noncomputable def c900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003c0cdf00830300c40f100c0c3030f0c0d
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c900t⟩
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  decide +kernel
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 2945196677
noncomputable def c901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30bfc20c0fc023c340cd0f37f02
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c901t⟩
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tl.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tr.values = true := by
  decide +kernel
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 3009196677
noncomputable def c902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30bfc20c0fc023c340cd0f37f02
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c902t⟩
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tl.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 3073196677
noncomputable def c903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc2ff08303000bc023c340cd0f37f02
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c903t⟩
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tl.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tr.values = true := by
  decide +kernel
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 3137196677
noncomputable def c904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc2000c303f00bf023c340cd0f37cc2
noncomputable def c904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c904tl c904tr
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c904t⟩
theorem c904tl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tl.values = true := by
  decide +kernel
theorem c904tr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tr.values = true := by
  decide +kernel
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c904tl c904tr (by decide +kernel) c904tl_closed c904tr_closed
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 3265196677
noncomputable def c905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333003c3cd30340cdf008c3c00c4cf000c0c303fc00f1
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c905t⟩
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  decide +kernel
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 3329196677
noncomputable def c906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf130340f1c3c4cf1f0f003100c0c3030f3031
noncomputable def c906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03ff33003f00f0ccf33303370cdf008f33
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c906t⟩
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tl.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tr.values = true := by
  decide +kernel
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 3393196677
noncomputable def c907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0d0c340f100c43310034ff030f0f3000c0c3033c0f3c
noncomputable def c907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333003ffc2f308fc200ccf02fc08c0203343cdf008cc2
noncomputable def c907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c907tl c907tr
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c907t⟩
theorem c907tl_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tl.values = true := by
  decide +kernel
theorem c907tr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tr.values = true := by
  decide +kernel
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c907tl c907tr (by decide +kernel) c907tl_closed c907tr_closed
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 3457196677
noncomputable def c908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370f13037c0d00c703100c0c3030f00f1
noncomputable def c908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00fc03cc0ffccccf30ccf3333ccfcf3
noncomputable def c908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c908tl c908tr
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c908t⟩
theorem c908tl_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tl.values = true := by
  decide +kernel
theorem c908tr_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tr.values = true := by
  decide +kernel
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c908tl c908tr (by decide +kernel) c908tl_closed c908tr_closed
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 3649196677
noncomputable def c909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30bfc20ccfc023c340cd0f37f02
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c909t⟩
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tl.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tr.values = true := by
  decide +kernel
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 3713196677
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc2ff08333f00bf023c340cd0f340c2
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 3777196677
noncomputable def c911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf13034f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c33303cc3f3fc0bcc203343cdf00bfc2
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c911t⟩
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tl.values = true := by
  decide +kernel
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tr.values = true := by
  decide +kernel
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 3969196677
noncomputable def c912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303003c0cd000bc0200c40f100c0c3030f0c0d
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c912t⟩
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  decide +kernel
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
