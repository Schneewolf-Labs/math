import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c2642M : Machine 4 := unpackMachine4 25065445337
noncomputable def c2642tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f032ff0c8fc313fcc400f10cf303fcc000c00c3003c30f031
noncomputable def c2642tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff3fffcfcff0cffc0fff0f0f80ff3fcfcbfff20c0f8f0ff
noncomputable def c2642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c2642tl c2642tr
noncomputable def c2642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2642t⟩
theorem c2642tl_closed : every (GhostNGram.checkLocal c2642M c2642S 2) c2642tl.values = true := by
  decide +kernel
theorem c2642tr_closed : every (GhostNGram.checkLocal c2642M c2642S 2) c2642tr.values = true := by
  decide +kernel
theorem c2642t_closed : every (GhostNGram.checkLocal c2642M c2642S 2) c2642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c2642tl c2642tr (by decide +kernel) c2642tl_closed c2642tr_closed
noncomputable def c2642 : VerifiedNonhalting4 := ⟨c2642M,
  GhostNGram.check_neverHalts c2642M c2642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2642t_closed)⟩
noncomputable def c2643M : Machine 4 := unpackMachine4 25065445497
noncomputable def c2643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff30f80f1f0c8ffc00c0cfcf0c43f3
noncomputable def c2643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2643t⟩
theorem c2643t_closed : every (GhostNGram.checkLocal c2643M c2643S 1) c2643t.values = true := by
  decide +kernel
noncomputable def c2643 : VerifiedNonhalting4 := ⟨c2643M,
  GhostNGram.check_neverHalts c2643M c2643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2643t_closed)⟩
noncomputable def c2644M : Machine 4 := unpackMachine4 25385461217
noncomputable def c2644tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca04000352328101560000a071aa0000281d6a80000a0578d1db37e8c6b476cdfa0abc1db37e8000000006000005da91808af076cdfa35ad1db37e8
noncomputable def c2644tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x55b66f8e15c56d9be38711580edc4dd45603b713578d00edd5dc6b4001f4d4abc1db7d35d6b40002874055b6edc258af0001f4d571580edc4d
noncomputable def c2644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1618397366813) c2644tll c2644tlr
noncomputable def c2644trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ae276cd6fa2b89db35bed50a0000e08002800058e000b76a563b1ad366f8e9d6b4d9be3a62bc366f8e9d456d9be384abc366f8e95e34d9be3a4ab28000382
noncomputable def c2644trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x31ad00ed9d3d6b403b674c0001db7697000a03b6ebd78d00ed9d30156001da5f1aa0007697c6a276cd6fb5a89db35be0000dbb520f5aa0007697
noncomputable def c2644tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1617220548030) c2644trl c2644trr
noncomputable def c2644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3373082802401) c2644tl c2644tr
noncomputable def c2644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x76dced9b6ed01db76a40038000), (unpackWindows 18 3 5 0x35ad635a5e3515e0abc6b54c6a9ad471a8af118ae255c7515e22b5c5602ac0028000), c2644t⟩
theorem c2644tll_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tll.values = true := by
  decide +kernel
theorem c2644tlr_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tlr.values = true := by
  decide +kernel
theorem c2644tl_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1618397366813) c2644tll c2644tlr (by decide +kernel) c2644tll_closed c2644tlr_closed
theorem c2644trl_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644trl.values = true := by
  decide +kernel
theorem c2644trr_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644trr.values = true := by
  decide +kernel
theorem c2644tr_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1617220548030) c2644trl c2644trr (by decide +kernel) c2644trl_closed c2644trr_closed
theorem c2644t_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3373082802401) c2644tl c2644tr (by decide +kernel) c2644tl_closed c2644tr_closed
noncomputable def c2644 : VerifiedNonhalting4 := ⟨c2644M,
  GhostNGram.check_neverHalts c2644M c2644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2644t_closed)⟩
noncomputable def c2645M : Machine 4 := unpackMachine4 25385501217
noncomputable def c2645tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff103c7cf10fc7c3100c03f000c7f31
noncomputable def c2645tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbfcd30cbf0d3037c0d3c37ccd
noncomputable def c2645tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2645tll c2645tlr
noncomputable def c2645trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe3cfbf3e33f8c3efccbcf2ffcbc3e
noncomputable def c2645trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffff83f303ffcff
noncomputable def c2645tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2645trl c2645trr
noncomputable def c2645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2645tl c2645tr
noncomputable def c2645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2645t⟩
theorem c2645tll_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tll.values = true := by
  decide +kernel
theorem c2645tlr_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tlr.values = true := by
  decide +kernel
theorem c2645tl_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2645tll c2645tlr (by decide +kernel) c2645tll_closed c2645tlr_closed
theorem c2645trl_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645trl.values = true := by
  decide +kernel
theorem c2645trr_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645trr.values = true := by
  decide +kernel
theorem c2645tr_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2645trl c2645trr (by decide +kernel) c2645trl_closed c2645trr_closed
theorem c2645t_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2645tl c2645tr (by decide +kernel) c2645tl_closed c2645tr_closed
noncomputable def c2645 : VerifiedNonhalting4 := ⟨c2645M,
  GhostNGram.check_neverHalts c2645M c2645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2645t_closed)⟩
noncomputable def c2646M : Machine 4 := unpackMachine4 25385509217
noncomputable def c2646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8c3ef037ccdff37cf10fc7c3100c03f003c7ff1
noncomputable def c2646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcffefff8cfe3cfbf3ef3f83f3
noncomputable def c2646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2646tl c2646tr
noncomputable def c2646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2646t⟩
theorem c2646tl_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646tl.values = true := by
  decide +kernel
theorem c2646tr_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646tr.values = true := by
  decide +kernel
theorem c2646t_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2646tl c2646tr (by decide +kernel) c2646tl_closed c2646tr_closed
noncomputable def c2646 : VerifiedNonhalting4 := ⟨c2646M,
  GhostNGram.check_neverHalts c2646M c2646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2646t_closed)⟩
noncomputable def c2647M : Machine 4 := unpackMachine4 25385517217
noncomputable def c2647tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7cf10fc7f3100c03f0f0c40f1
noncomputable def c2647tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbcf2ffcbc32fc37ccdff37f32
noncomputable def c2647tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2647tll c2647tlr
noncomputable def c2647trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffffe0fcfcfe3cfbf3e33f8ffe
noncomputable def c2647trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c2647tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c2647trl c2647trr
noncomputable def c2647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2647tl c2647tr
noncomputable def c2647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2647t⟩
theorem c2647tll_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647tll.values = true := by
  decide +kernel
theorem c2647tlr_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647tlr.values = true := by
  decide +kernel
theorem c2647tl_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2647tll c2647tlr (by decide +kernel) c2647tll_closed c2647tlr_closed
theorem c2647trl_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647trl.values = true := by
  decide +kernel
theorem c2647trr_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647trr.values = true := by
  decide +kernel
theorem c2647tr_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c2647trl c2647trr (by decide +kernel) c2647trl_closed c2647trr_closed
theorem c2647t_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2647tl c2647tr (by decide +kernel) c2647tl_closed c2647tr_closed
noncomputable def c2647 : VerifiedNonhalting4 := ⟨c2647M,
  GhostNGram.check_neverHalts c2647M c2647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2647t_closed)⟩
noncomputable def c2648M : Machine 4 := unpackMachine4 25385541217
noncomputable def c2648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f0f7cfdfff40f100c03f0f0c43f1
noncomputable def c2648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff33f8ffe0fcfcff
noncomputable def c2648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2648tl c2648tr
noncomputable def c2648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2648t⟩
theorem c2648tl_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tl.values = true := by
  decide +kernel
theorem c2648tr_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tr.values = true := by
  decide +kernel
theorem c2648t_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2648tl c2648tr (by decide +kernel) c2648tl_closed c2648tr_closed
noncomputable def c2648 : VerifiedNonhalting4 := ⟨c2648M,
  GhostNGram.check_neverHalts c2648M c2648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2648t_closed)⟩
noncomputable def c2649M : Machine 4 := unpackMachine4 25385549217
noncomputable def c2649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbcfdfff7c3203c43f100c03f0f0c7c3d
noncomputable def c2649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffff83f333fbcfe3ff8cff
noncomputable def c2649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2649tl c2649tr
noncomputable def c2649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2649t⟩
theorem c2649tl_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649tl.values = true := by
  decide +kernel
theorem c2649tr_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649tr.values = true := by
  decide +kernel
theorem c2649t_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2649tl c2649tr (by decide +kernel) c2649tl_closed c2649tr_closed
noncomputable def c2649 : VerifiedNonhalting4 := ⟨c2649M,
  GhostNGram.check_neverHalts c2649M c2649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2649t_closed)⟩
noncomputable def c2650M : Machine 4 := unpackMachine4 25385557217
noncomputable def c2650tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e0cff8f3fd3fff7f032003c40ff1000c00ff03c0c4f0fd
noncomputable def c2650tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3ffffc3fc33ff03fcff03f3c3fcf3ff
noncomputable def c2650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c2650tl c2650tr
noncomputable def c2650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2650t⟩
theorem c2650tl_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650tl.values = true := by
  decide +kernel
theorem c2650tr_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650tr.values = true := by
  decide +kernel
theorem c2650t_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c2650tl c2650tr (by decide +kernel) c2650tl_closed c2650tr_closed
noncomputable def c2650 : VerifiedNonhalting4 := ⟨c2650M,
  GhostNGram.check_neverHalts c2650M c2650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2650t_closed)⟩
noncomputable def c2651M : Machine 4 := unpackMachine4 25385581217
noncomputable def c2651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd03c43f100c03f0f0c7c3d
noncomputable def c2651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3ff83f3f0c8c3e33f8cff
noncomputable def c2651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2651tl c2651tr
noncomputable def c2651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2651t⟩
theorem c2651tl_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651tl.values = true := by
  decide +kernel
theorem c2651tr_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651tr.values = true := by
  decide +kernel
theorem c2651t_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2651tl c2651tr (by decide +kernel) c2651tl_closed c2651tr_closed
noncomputable def c2651 : VerifiedNonhalting4 := ⟨c2651M,
  GhostNGram.check_neverHalts c2651M c2651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2651t_closed)⟩
noncomputable def c2652M : Machine 4 := unpackMachine4 25385589217
noncomputable def c2652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbcfdfff7c3203c43f100c03f0f0c7c3d
noncomputable def c2652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc3f3f3f8ffefff8cff
noncomputable def c2652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2652tl c2652tr
noncomputable def c2652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2652t⟩
theorem c2652tl_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652tl.values = true := by
  decide +kernel
theorem c2652tr_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652tr.values = true := by
  decide +kernel
theorem c2652t_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2652tl c2652tr (by decide +kernel) c2652tl_closed c2652tr_closed
noncomputable def c2652 : VerifiedNonhalting4 := ⟨c2652M,
  GhostNGram.check_neverHalts c2652M c2652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2652t_closed)⟩
noncomputable def c2653M : Machine 4 := unpackMachine4 25385597217
noncomputable def c2653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f0f7cfdfff40f100c03f0f0c43f1
noncomputable def c2653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff33f8ffe0fcfcff
noncomputable def c2653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2653tl c2653tr
noncomputable def c2653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2653t⟩
theorem c2653tl_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653tl.values = true := by
  decide +kernel
theorem c2653tr_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653tr.values = true := by
  decide +kernel
theorem c2653t_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2653tl c2653tr (by decide +kernel) c2653tl_closed c2653tr_closed
noncomputable def c2653 : VerifiedNonhalting4 := ⟨c2653M,
  GhostNGram.check_neverHalts c2653M c2653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2653t_closed)⟩
noncomputable def c2654M : Machine 4 := unpackMachine4 25513445217
noncomputable def c2654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f230f80f100c3c31f0c83f3
noncomputable def c2654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2654t⟩
theorem c2654t_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654t.values = true := by
  decide +kernel
noncomputable def c2654 : VerifiedNonhalting4 := ⟨c2654M,
  GhostNGram.check_neverHalts c2654M c2654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2654t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176
