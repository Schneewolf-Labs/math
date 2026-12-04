import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c3623M : Machine 4 := unpackMachine4 21798389457
noncomputable def c3623tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff0f0fcfc3f3f03c000c0f0303c0f030fc
noncomputable def c3623tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f430fd3c3f4f03dfcff3f031003c7f03d
noncomputable def c3623tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c3623tll c3623tlr
noncomputable def c3623trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff8f0fefc3f8303e3cff7f3fdfc0c830fe
noncomputable def c3623trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3fffffe3c3fc3ffe3cffbf3fe03ff8fffe
noncomputable def c3623tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c3623trl c3623trr
noncomputable def c3623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c3623tl c3623tr
noncomputable def c3623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3623t⟩
theorem c3623tll_closed : every (GhostNGram.checkLocal c3623M c3623S 2) c3623tll.values = true := by
  decide +kernel
theorem c3623tlr_closed : every (GhostNGram.checkLocal c3623M c3623S 2) c3623tlr.values = true := by
  decide +kernel
theorem c3623tl_closed : every (GhostNGram.checkLocal c3623M c3623S 2) c3623tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c3623tll c3623tlr (by decide +kernel) c3623tll_closed c3623tlr_closed
theorem c3623trl_closed : every (GhostNGram.checkLocal c3623M c3623S 2) c3623trl.values = true := by
  decide +kernel
theorem c3623trr_closed : every (GhostNGram.checkLocal c3623M c3623S 2) c3623trr.values = true := by
  decide +kernel
theorem c3623tr_closed : every (GhostNGram.checkLocal c3623M c3623S 2) c3623tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c3623trl c3623trr (by decide +kernel) c3623trl_closed c3623trr_closed
theorem c3623t_closed : every (GhostNGram.checkLocal c3623M c3623S 2) c3623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c3623tl c3623tr (by decide +kernel) c3623tl_closed c3623tr_closed
noncomputable def c3623 : VerifiedNonhalting4 := ⟨c3623M,
  GhostNGram.check_neverHalts c3623M c3623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3623t_closed)⟩
noncomputable def c3624M : Machine 4 := unpackMachine4 23078389457
noncomputable def c3624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c30f0f3cfc
noncomputable def c3624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3ffbffe33ffcfef0c8c3e33f83fe
noncomputable def c3624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3624tl c3624tr
noncomputable def c3624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3624t⟩
theorem c3624tl_closed : every (GhostNGram.checkLocal c3624M c3624S 1) c3624tl.values = true := by
  decide +kernel
theorem c3624tr_closed : every (GhostNGram.checkLocal c3624M c3624S 1) c3624tr.values = true := by
  decide +kernel
theorem c3624t_closed : every (GhostNGram.checkLocal c3624M c3624S 1) c3624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3624tl c3624tr (by decide +kernel) c3624tl_closed c3624tr_closed
noncomputable def c3624 : VerifiedNonhalting4 := ⟨c3624M,
  GhostNGram.check_neverHalts c3624M c3624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3624t_closed)⟩
noncomputable def c3625M : Machine 4 := unpackMachine4 35349477
noncomputable def c3625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffbffe30fbc3e0ff80f133f4cfc00c3c30f3f3cfd
noncomputable def c3625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3625t⟩
theorem c3625t_closed : every (GhostNGram.checkLocal c3625M c3625S 1) c3625t.values = true := by
  decide +kernel
noncomputable def c3625 : VerifiedNonhalting4 := ⟨c3625M,
  GhostNGram.check_neverHalts c3625M c3625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3625t_closed)⟩
noncomputable def c3626M : Machine 4 := unpackMachine4 1315349497
noncomputable def c3626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cffefffbc3ef3f4c3e0ffbcf103c4cf133f0030c0c3c30f3f0cfd
noncomputable def c3626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3626t⟩
theorem c3626t_closed : every (GhostNGram.checkLocal c3626M c3626S 1) c3626t.values = true := by
  decide +kernel
noncomputable def c3626 : VerifiedNonhalting4 := ⟨c3626M,
  GhostNGram.check_neverHalts c3626M c3626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3626t_closed)⟩
noncomputable def c3627M : Machine 4 := unpackMachine4 2595509497
noncomputable def c3627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf133f3cfc00c3030f0c3031
noncomputable def c3627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fcff8ffefffbc3ef3f4c0230f83fe
noncomputable def c3627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3627tl c3627tr
noncomputable def c3627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3627t⟩
theorem c3627tl_closed : every (GhostNGram.checkLocal c3627M c3627S 1) c3627tl.values = true := by
  decide +kernel
theorem c3627tr_closed : every (GhostNGram.checkLocal c3627M c3627S 1) c3627tr.values = true := by
  decide +kernel
theorem c3627t_closed : every (GhostNGram.checkLocal c3627M c3627S 1) c3627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3627tl c3627tr (by decide +kernel) c3627tl_closed c3627tr_closed
noncomputable def c3627 : VerifiedNonhalting4 := ⟨c3627M,
  GhostNGram.check_neverHalts c3627M c3627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3627t_closed)⟩
noncomputable def c3628M : Machine 4 := unpackMachine4 2595669497
noncomputable def c3628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cffefff83fe3008c3ecff8cfd03c70f1f3f0030f0c0cfcc0c7cfd
noncomputable def c3628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3628t⟩
theorem c3628t_closed : every (GhostNGram.checkLocal c3628M c3628S 1) c3628t.values = true := by
  decide +kernel
noncomputable def c3628 : VerifiedNonhalting4 := ⟨c3628M,
  GhostNGram.check_neverHalts c3628M c3628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3628t_closed)⟩
noncomputable def c3629M : Machine 4 := unpackMachine4 2595829497
noncomputable def c3629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f7cfc00c3c3033f3031
noncomputable def c3629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cffefff83fec008c0230fb3fe
noncomputable def c3629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c3629tl c3629tr
noncomputable def c3629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3629t⟩
theorem c3629tl_closed : every (GhostNGram.checkLocal c3629M c3629S 1) c3629tl.values = true := by
  decide +kernel
theorem c3629tr_closed : every (GhostNGram.checkLocal c3629M c3629S 1) c3629tr.values = true := by
  decide +kernel
theorem c3629t_closed : every (GhostNGram.checkLocal c3629M c3629S 1) c3629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c3629tl c3629tr (by decide +kernel) c3629tl_closed c3629tr_closed
noncomputable def c3629 : VerifiedNonhalting4 := ⟨c3629M,
  GhostNGram.check_neverHalts c3629M c3629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3629t_closed)⟩
noncomputable def c3630M : Machine 4 := unpackMachine4 2596629497
noncomputable def c3630tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff430fdf0ff7c03df00c400f1f03f433fc3ffc030fc3c3c00030cc0c0f0303cfc03ffc
noncomputable def c3630tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcf3c33cf3cf03ff83f3e00ff8f00f0c0f8ffc2f00f8f0c20fff730023cf08333e
noncomputable def c3630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249853) c3630tl c3630tr
noncomputable def c3630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c3630t⟩
theorem c3630tl_closed : every (GhostNGram.checkLocal c3630M c3630S 2) c3630tl.values = true := by
  decide +kernel
theorem c3630tr_closed : every (GhostNGram.checkLocal c3630M c3630S 2) c3630tr.values = true := by
  decide +kernel
theorem c3630t_closed : every (GhostNGram.checkLocal c3630M c3630S 2) c3630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249853) c3630tl c3630tr (by decide +kernel) c3630tl_closed c3630tr_closed
noncomputable def c3630 : VerifiedNonhalting4 := ⟨c3630M,
  GhostNGram.check_neverHalts c3630M c3630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3630t_closed)⟩
noncomputable def c3631M : Machine 4 := unpackMachine4 2596789497
noncomputable def c3631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc0c40f1c3c7cfc00c3c3033f0031
noncomputable def c3631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffff800fc03f3fe3008c3e0ff8ffe
noncomputable def c3631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3631tl c3631tr
noncomputable def c3631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3631t⟩
theorem c3631tl_closed : every (GhostNGram.checkLocal c3631M c3631S 1) c3631tl.values = true := by
  decide +kernel
theorem c3631tr_closed : every (GhostNGram.checkLocal c3631M c3631S 1) c3631tr.values = true := by
  decide +kernel
theorem c3631t_closed : every (GhostNGram.checkLocal c3631M c3631S 1) c3631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3631tl c3631tr (by decide +kernel) c3631tl_closed c3631tr_closed
noncomputable def c3631 : VerifiedNonhalting4 := ⟨c3631M,
  GhostNGram.check_neverHalts c3631M c3631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3631t_closed)⟩
noncomputable def c3632M : Machine 4 := unpackMachine4 2597109497
noncomputable def c3632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cffefff83fe30c8c3ecff8cfd03c70f1f3f0030f0c0cfcc0c7cfd
noncomputable def c3632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3632t⟩
theorem c3632t_closed : every (GhostNGram.checkLocal c3632M c3632S 1) c3632t.values = true := by
  decide +kernel
noncomputable def c3632 : VerifiedNonhalting4 := ⟨c3632M,
  GhostNGram.check_neverHalts c3632M c3632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3632t_closed)⟩
noncomputable def c3633M : Machine 4 := unpackMachine4 2597269497
noncomputable def c3633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1c3c7cfc00c3c3033f3031
noncomputable def c3633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cffefff83fe30cbc3230fb3fe
noncomputable def c3633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3633tl c3633tr
noncomputable def c3633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3633t⟩
theorem c3633tl_closed : every (GhostNGram.checkLocal c3633M c3633S 1) c3633tl.values = true := by
  decide +kernel
theorem c3633tr_closed : every (GhostNGram.checkLocal c3633M c3633S 1) c3633tr.values = true := by
  decide +kernel
theorem c3633t_closed : every (GhostNGram.checkLocal c3633M c3633S 1) c3633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3633tl c3633tr (by decide +kernel) c3633tl_closed c3633tr_closed
noncomputable def c3633 : VerifiedNonhalting4 := ⟨c3633M,
  GhostNGram.check_neverHalts c3633M c3633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3633t_closed)⟩
noncomputable def c3634M : Machine 4 := unpackMachine4 2597429497
noncomputable def c3634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1c3c7cfc00c3c3033f3031
noncomputable def c3634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cffefff83fe30cbc3230fb3fe
noncomputable def c3634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3634tl c3634tr
noncomputable def c3634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3634t⟩
theorem c3634tl_closed : every (GhostNGram.checkLocal c3634M c3634S 1) c3634tl.values = true := by
  decide +kernel
theorem c3634tr_closed : every (GhostNGram.checkLocal c3634M c3634S 1) c3634tr.values = true := by
  decide +kernel
theorem c3634t_closed : every (GhostNGram.checkLocal c3634M c3634S 1) c3634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3634tl c3634tr (by decide +kernel) c3634tl_closed c3634tr_closed
noncomputable def c3634 : VerifiedNonhalting4 := ⟨c3634M,
  GhostNGram.check_neverHalts c3634M c3634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3634t_closed)⟩
noncomputable def c3635M : Machine 4 := unpackMachine4 2597909497
noncomputable def c3635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1f3f303103c70fc00c3c3003f0cfc
noncomputable def c3635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3ffbffe303c3fef3f4c3230fb3fe
noncomputable def c3635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3635tl c3635tr
noncomputable def c3635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3635t⟩
theorem c3635tl_closed : every (GhostNGram.checkLocal c3635M c3635S 1) c3635tl.values = true := by
  decide +kernel
theorem c3635tr_closed : every (GhostNGram.checkLocal c3635M c3635S 1) c3635tr.values = true := by
  decide +kernel
theorem c3635t_closed : every (GhostNGram.checkLocal c3635M c3635S 1) c3635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3635tl c3635tr (by decide +kernel) c3635tl_closed c3635tr_closed
noncomputable def c3635 : VerifiedNonhalting4 := ⟨c3635M,
  GhostNGram.check_neverHalts c3635M c3635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3635t_closed)⟩
noncomputable def c3636M : Machine 4 := unpackMachine4 2598069497
noncomputable def c3636tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0ff433fdf00f7c0fd0c3f43ffcf00c430fc000c0f0300cff000f1
noncomputable def c3636tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf03ff8f00f3c33cfff20c0f8f0f20fff730323cfc803fe
noncomputable def c3636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249853) c3636tl c3636tr
noncomputable def c3636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c3636t⟩
theorem c3636tl_closed : every (GhostNGram.checkLocal c3636M c3636S 2) c3636tl.values = true := by
  decide +kernel
theorem c3636tr_closed : every (GhostNGram.checkLocal c3636M c3636S 2) c3636tr.values = true := by
  decide +kernel
theorem c3636t_closed : every (GhostNGram.checkLocal c3636M c3636S 2) c3636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249853) c3636tl c3636tr (by decide +kernel) c3636tl_closed c3636tr_closed
noncomputable def c3636 : VerifiedNonhalting4 := ⟨c3636M,
  GhostNGram.check_neverHalts c3636M c3636S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3636t_closed)⟩
noncomputable def c3637M : Machine 4 := unpackMachine4 3875509497
noncomputable def c3637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f3ffbffe0ffb00230fb3fe33f40f1c3c4cfc00c3c30f3f3cfd
noncomputable def c3637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3637t⟩
theorem c3637t_closed : every (GhostNGram.checkLocal c3637M c3637S 1) c3637t.values = true := by
  decide +kernel
noncomputable def c3637 : VerifiedNonhalting4 := ⟨c3637M,
  GhostNGram.check_neverHalts c3637M c3637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3637t_closed)⟩
noncomputable def c3638M : Machine 4 := unpackMachine4 3875669497
noncomputable def c3638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc0c40f1c3c7cfc00c3c3033f0031
noncomputable def c3638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cffefff83fec008c0230fb3fe
noncomputable def c3638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3638tl c3638tr
noncomputable def c3638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3638t⟩
theorem c3638tl_closed : every (GhostNGram.checkLocal c3638M c3638S 1) c3638tl.values = true := by
  decide +kernel
theorem c3638tr_closed : every (GhostNGram.checkLocal c3638M c3638S 1) c3638tr.values = true := by
  decide +kernel
theorem c3638t_closed : every (GhostNGram.checkLocal c3638M c3638S 1) c3638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3638tl c3638tr (by decide +kernel) c3638tl_closed c3638tr_closed
noncomputable def c3638 : VerifiedNonhalting4 := ⟨c3638M,
  GhostNGram.check_neverHalts c3638M c3638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3638t_closed)⟩
noncomputable def c3639M : Machine 4 := unpackMachine4 3875829497
noncomputable def c3639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cffefff83fec008c3ecffbcfdc3c4cfdf3f0030f0c0cfc03c4002
noncomputable def c3639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3639t⟩
theorem c3639t_closed : every (GhostNGram.checkLocal c3639M c3639S 1) c3639t.values = true := by
  decide +kernel
noncomputable def c3639 : VerifiedNonhalting4 := ⟨c3639M,
  GhostNGram.check_neverHalts c3639M c3639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3639t_closed)⟩
noncomputable def c3640M : Machine 4 := unpackMachine4 3876309497
noncomputable def c3640t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00ff0008303e00ff800f1000c0f0300c3f030fd
noncomputable def c3640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c3640t⟩
theorem c3640t_closed : every (GhostNGram.checkLocal c3640M c3640S 2) c3640t.values = true := by
  decide +kernel
noncomputable def c3640 : VerifiedNonhalting4 := ⟨c3640M,
  GhostNGram.check_neverHalts c3640M c3640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3640t_closed)⟩
noncomputable def c3641M : Machine 4 := unpackMachine4 3876629497
noncomputable def c3641t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03cf0020c0f803fe003c430fd000c0f0300c3f3c002
noncomputable def c3641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c3641t⟩
theorem c3641t_closed : every (GhostNGram.checkLocal c3641M c3641S 2) c3641t.values = true := by
  decide +kernel
noncomputable def c3641 : VerifiedNonhalting4 := ⟨c3641M,
  GhostNGram.check_neverHalts c3641M c3641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3641t_closed)⟩
noncomputable def c3642M : Machine 4 := unpackMachine4 3877109497
noncomputable def c3642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70f103f70fd33f3cfc00c0c30f0c00f1
noncomputable def c3642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03f3fe3ffbffeffc8c3e0fcb3f23fc83fe
noncomputable def c3642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3642tl c3642tr
noncomputable def c3642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3642t⟩
theorem c3642tl_closed : every (GhostNGram.checkLocal c3642M c3642S 1) c3642tl.values = true := by
  decide +kernel
theorem c3642tr_closed : every (GhostNGram.checkLocal c3642M c3642S 1) c3642tr.values = true := by
  decide +kernel
theorem c3642t_closed : every (GhostNGram.checkLocal c3642M c3642S 1) c3642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3642tl c3642tr (by decide +kernel) c3642tl_closed c3642tr_closed
noncomputable def c3642 : VerifiedNonhalting4 := ⟨c3642M,
  GhostNGram.check_neverHalts c3642M c3642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3642t_closed)⟩
noncomputable def c3643M : Machine 4 := unpackMachine4 3877269497
noncomputable def c3643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1c3c7cfc00c3c3033f0c31
noncomputable def c3643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cffefff83fec0cbc3230fb3fe
noncomputable def c3643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3643tl c3643tr
noncomputable def c3643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3643t⟩
theorem c3643tl_closed : every (GhostNGram.checkLocal c3643M c3643S 1) c3643tl.values = true := by
  decide +kernel
theorem c3643tr_closed : every (GhostNGram.checkLocal c3643M c3643S 1) c3643tr.values = true := by
  decide +kernel
theorem c3643t_closed : every (GhostNGram.checkLocal c3643M c3643S 1) c3643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3643tl c3643tr (by decide +kernel) c3643tl_closed c3643tr_closed
noncomputable def c3643 : VerifiedNonhalting4 := ⟨c3643M,
  GhostNGram.check_neverHalts c3643M c3643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3643t_closed)⟩
noncomputable def c3644M : Machine 4 := unpackMachine4 3877429497
noncomputable def c3644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f7cfc00c3c3033f00f1
noncomputable def c3644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cffefff83fe30cbc3230fb3fe
noncomputable def c3644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3644tl c3644tr
noncomputable def c3644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3644t⟩
theorem c3644tl_closed : every (GhostNGram.checkLocal c3644M c3644S 1) c3644tl.values = true := by
  decide +kernel
theorem c3644tr_closed : every (GhostNGram.checkLocal c3644M c3644S 1) c3644tr.values = true := by
  decide +kernel
theorem c3644t_closed : every (GhostNGram.checkLocal c3644M c3644S 1) c3644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3644tl c3644tr (by decide +kernel) c3644tl_closed c3644tr_closed
noncomputable def c3644 : VerifiedNonhalting4 := ⟨c3644M,
  GhostNGram.check_neverHalts c3644M c3644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3644t_closed)⟩
noncomputable def c3645M : Machine 4 := unpackMachine4 3878069497
noncomputable def c3645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cffefffbc3ec0c8c3e0ff8cfd33c7cf1f3f0030f0c0cfc03c7cfd
noncomputable def c3645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3645t⟩
theorem c3645t_closed : every (GhostNGram.checkLocal c3645M c3645S 1) c3645t.values = true := by
  decide +kernel
noncomputable def c3645 : VerifiedNonhalting4 := ⟨c3645M,
  GhostNGram.check_neverHalts c3645M c3645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3645t_closed)⟩
noncomputable def c3646M : Machine 4 := unpackMachine4 3878229497
noncomputable def c3646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f3ffbffe30f8cf2f3c83fef3f40f133f4cfc00c3c30f3f3032
noncomputable def c3646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3646t⟩
theorem c3646t_closed : every (GhostNGram.checkLocal c3646M c3646S 1) c3646t.values = true := by
  decide +kernel
noncomputable def c3646 : VerifiedNonhalting4 := ⟨c3646M,
  GhostNGram.check_neverHalts c3646M c3646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3646t_closed)⟩
noncomputable def c3647M : Machine 4 := unpackMachine4 5219349497
noncomputable def c3647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ffffb003cff8c3e0ff8ffe33f40f1c3c4cfc00c3c30f3f3cfd
noncomputable def c3647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3647t⟩
theorem c3647t_closed : every (GhostNGram.checkLocal c3647M c3647S 1) c3647t.values = true := by
  decide +kernel
noncomputable def c3647 : VerifiedNonhalting4 := ⟨c3647M,
  GhostNGram.check_neverHalts c3647M c3647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3647t_closed)⟩
noncomputable def c3648M : Machine 4 := unpackMachine4 5411349497
noncomputable def c3648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c003c00cffe0ffb3fefffbcfdc3c4cfdf3f0030f0c0cfc03c4c3e
noncomputable def c3648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3648t⟩
theorem c3648t_closed : every (GhostNGram.checkLocal c3648M c3648S 1) c3648t.values = true := by
  decide +kernel
noncomputable def c3648 : VerifiedNonhalting4 := ⟨c3648M,
  GhostNGram.check_neverHalts c3648M c3648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3648t_closed)⟩
noncomputable def c3649M : Machine 4 := unpackMachine4 5539349497
noncomputable def c3649t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00f0c0f803fef000c00f1000c0f0300c3f030fd
noncomputable def c3649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c3649t⟩
theorem c3649t_closed : every (GhostNGram.checkLocal c3649M c3649S 2) c3649t.values = true := by
  decide +kernel
noncomputable def c3649 : VerifiedNonhalting4 := ⟨c3649M,
  GhostNGram.check_neverHalts c3649M c3649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3649t_closed)⟩
noncomputable def c3650M : Machine 4 := unpackMachine4 5731349497
noncomputable def c3650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe33f7cfd30fbcfc00c3c3033f00f1
noncomputable def c3650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cc03fff8003c00fc03
noncomputable def c3650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3650tl c3650tr
noncomputable def c3650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3650t⟩
theorem c3650tl_closed : every (GhostNGram.checkLocal c3650M c3650S 1) c3650tl.values = true := by
  decide +kernel
theorem c3650tr_closed : every (GhostNGram.checkLocal c3650M c3650S 1) c3650tr.values = true := by
  decide +kernel
theorem c3650t_closed : every (GhostNGram.checkLocal c3650M c3650S 1) c3650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3650tl c3650tr (by decide +kernel) c3650tl_closed c3650tr_closed
noncomputable def c3650 : VerifiedNonhalting4 := ⟨c3650M,
  GhostNGram.check_neverHalts c3650M c3650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3650t_closed)⟩
noncomputable def c3651M : Machine 4 := unpackMachine4 6051349497
noncomputable def c3651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f7cfc00c3c3033f00f1
noncomputable def c3651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc33f0cfffe0ffb3fe3ffb033
noncomputable def c3651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3651tl c3651tr
noncomputable def c3651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3651t⟩
theorem c3651tl_closed : every (GhostNGram.checkLocal c3651M c3651S 1) c3651tl.values = true := by
  decide +kernel
theorem c3651tr_closed : every (GhostNGram.checkLocal c3651M c3651S 1) c3651tr.values = true := by
  decide +kernel
theorem c3651t_closed : every (GhostNGram.checkLocal c3651M c3651S 1) c3651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3651tl c3651tr (by decide +kernel) c3651tl_closed c3651tr_closed
noncomputable def c3651 : VerifiedNonhalting4 := ⟨c3651M,
  GhostNGram.check_neverHalts c3651M c3651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3651t_closed)⟩
noncomputable def c3652M : Machine 4 := unpackMachine4 6179349497
noncomputable def c3652tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f3f03c0c3f0f0f0000c0f030f03c3f0f0
noncomputable def c3652tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff7f3f10c3f400f10cff0f3fcfcff0f3f1
noncomputable def c3652tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258300) c3652tll c3652tlr
noncomputable def c3652tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc33ff00f3c33fc00ff00cff0333c03ffffe0fff8fffe00ffbf3fd0c0fbf0fe03ffb0033
noncomputable def c3652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c3652tl c3652tr
noncomputable def c3652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3652t⟩
theorem c3652tll_closed : every (GhostNGram.checkLocal c3652M c3652S 2) c3652tll.values = true := by
  decide +kernel
theorem c3652tlr_closed : every (GhostNGram.checkLocal c3652M c3652S 2) c3652tlr.values = true := by
  decide +kernel
theorem c3652tl_closed : every (GhostNGram.checkLocal c3652M c3652S 2) c3652tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258300) c3652tll c3652tlr (by decide +kernel) c3652tll_closed c3652tlr_closed
theorem c3652tr_closed : every (GhostNGram.checkLocal c3652M c3652S 2) c3652tr.values = true := by
  decide +kernel
theorem c3652t_closed : every (GhostNGram.checkLocal c3652M c3652S 2) c3652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c3652tl c3652tr (by decide +kernel) c3652tl_closed c3652tr_closed
noncomputable def c3652 : VerifiedNonhalting4 := ⟨c3652M,
  GhostNGram.check_neverHalts c3652M c3652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3652t_closed)⟩
noncomputable def c3653M : Machine 4 := unpackMachine4 6243349497
noncomputable def c3653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fffec0cc3fe30fbc3e3ff8cfd33c7cf1f3f0030f0c0cfc03c7cfd
noncomputable def c3653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3653t⟩
theorem c3653t_closed : every (GhostNGram.checkLocal c3653M c3653S 1) c3653t.values = true := by
  decide +kernel
noncomputable def c3653 : VerifiedNonhalting4 := ⟨c3653M,
  GhostNGram.check_neverHalts c3653M c3653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3653t_closed)⟩
noncomputable def c3654M : Machine 4 := unpackMachine4 6371349497
noncomputable def c3654tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7ffc03c7cfc00c3c3033f0ffc
noncomputable def c3654tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfffe00cf3fef3f4c3e0ff8ffe
noncomputable def c3654tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3654tll c3654tlr
noncomputable def c3654trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cff3ffcc3f3c3cccf3f3cf3f3
noncomputable def c3654trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccff03c0cfc33c3cf
noncomputable def c3654tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c3654trl c3654trr
noncomputable def c3654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c3654tl c3654tr
noncomputable def c3654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3654t⟩
theorem c3654tll_closed : every (GhostNGram.checkLocal c3654M c3654S 1) c3654tll.values = true := by
  decide +kernel
theorem c3654tlr_closed : every (GhostNGram.checkLocal c3654M c3654S 1) c3654tlr.values = true := by
  decide +kernel
theorem c3654tl_closed : every (GhostNGram.checkLocal c3654M c3654S 1) c3654tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3654tll c3654tlr (by decide +kernel) c3654tll_closed c3654tlr_closed
theorem c3654trl_closed : every (GhostNGram.checkLocal c3654M c3654S 1) c3654trl.values = true := by
  decide +kernel
theorem c3654trr_closed : every (GhostNGram.checkLocal c3654M c3654S 1) c3654trr.values = true := by
  decide +kernel
theorem c3654tr_closed : every (GhostNGram.checkLocal c3654M c3654S 1) c3654tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c3654trl c3654trr (by decide +kernel) c3654trl_closed c3654trr_closed
theorem c3654t_closed : every (GhostNGram.checkLocal c3654M c3654S 1) c3654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c3654tl c3654tr (by decide +kernel) c3654tl_closed c3654tr_closed
noncomputable def c3654 : VerifiedNonhalting4 := ⟨c3654M,
  GhostNGram.check_neverHalts c3654M c3654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3654t_closed)⟩
noncomputable def c3655M : Machine 4 := unpackMachine4 7779349497
noncomputable def c3655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf133f3cfc03c4c3c00c3030f0c3c3c
noncomputable def c3655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3ffbffef00fc3e33f7cfd30f83fe
noncomputable def c3655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3655tl c3655tr
noncomputable def c3655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3655t⟩
theorem c3655tl_closed : every (GhostNGram.checkLocal c3655M c3655S 1) c3655tl.values = true := by
  decide +kernel
theorem c3655tr_closed : every (GhostNGram.checkLocal c3655M c3655S 1) c3655tr.values = true := by
  decide +kernel
theorem c3655t_closed : every (GhostNGram.checkLocal c3655M c3655S 1) c3655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3655tl c3655tr (by decide +kernel) c3655tl_closed c3655tr_closed
noncomputable def c3655 : VerifiedNonhalting4 := ⟨c3655M,
  GhostNGram.check_neverHalts c3655M c3655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3655t_closed)⟩
noncomputable def c3656M : Machine 4 := unpackMachine4 7971349497
noncomputable def c3656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf3f00f1c3c7c3c00c3c3030f0cfc
noncomputable def c3656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f000f003f00cffe30f83fecffbffe
noncomputable def c3656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3656tl c3656tr
noncomputable def c3656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3656t⟩
theorem c3656tl_closed : every (GhostNGram.checkLocal c3656M c3656S 1) c3656tl.values = true := by
  decide +kernel
theorem c3656tr_closed : every (GhostNGram.checkLocal c3656M c3656S 1) c3656tr.values = true := by
  decide +kernel
theorem c3656t_closed : every (GhostNGram.checkLocal c3656M c3656S 1) c3656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3656tl c3656tr (by decide +kernel) c3656tl_closed c3656tr_closed
noncomputable def c3656 : VerifiedNonhalting4 := ⟨c3656M,
  GhostNGram.check_neverHalts c3656M c3656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3656t_closed)⟩
noncomputable def c3657M : Machine 4 := unpackMachine4 8099349497
noncomputable def c3657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc3e0ffbc0333f00f100c3c3030f0cfd
noncomputable def c3657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3657t⟩
theorem c3657t_closed : every (GhostNGram.checkLocal c3657M c3657S 1) c3657t.values = true := by
  decide +kernel
noncomputable def c3657 : VerifiedNonhalting4 := ⟨c3657M,
  GhostNGram.check_neverHalts c3657M c3657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3657t_closed)⟩
noncomputable def c3658M : Machine 4 := unpackMachine4 8163349497
noncomputable def c3658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc0f30f80fe0ff80f130f4c3c00c3c3033f0cfd
noncomputable def c3658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3658t⟩
theorem c3658t_closed : every (GhostNGram.checkLocal c3658M c3658S 1) c3658t.values = true := by
  decide +kernel
noncomputable def c3658 : VerifiedNonhalting4 := ⟨c3658M,
  GhostNGram.check_neverHalts c3658M c3658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3658t_closed)⟩
noncomputable def c3659M : Machine 4 := unpackMachine4 8227349497
noncomputable def c3659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc3e0ffbc0333f00f100c3c3030f0cfd
noncomputable def c3659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3659t⟩
theorem c3659t_closed : every (GhostNGram.checkLocal c3659M c3659S 1) c3659t.values = true := by
  decide +kernel
noncomputable def c3659 : VerifiedNonhalting4 := ⟨c3659M,
  GhostNGram.check_neverHalts c3659M c3659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3659t_closed)⟩
noncomputable def c3660M : Machine 4 := unpackMachine4 8291349497
noncomputable def c3660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff00c3fe300c00f33f4cfc03c403c00c3c3030f0c3e
noncomputable def c3660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3660t⟩
theorem c3660t_closed : every (GhostNGram.checkLocal c3660M c3660S 1) c3660t.values = true := by
  decide +kernel
noncomputable def c3660 : VerifiedNonhalting4 := ⟨c3660M,
  GhostNGram.check_neverHalts c3660M c3660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3660t_closed)⟩
noncomputable def c3661M : Machine 4 := unpackMachine4 8419349497
noncomputable def c3661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ffffbc330ffbcfd30f8ffe03c4cfcf3f0c3c00c3c30f0f0cfd
noncomputable def c3661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3661t⟩
theorem c3661t_closed : every (GhostNGram.checkLocal c3661M c3661S 1) c3661t.values = true := by
  decide +kernel
noncomputable def c3661 : VerifiedNonhalting4 := ⟨c3661M,
  GhostNGram.check_neverHalts c3661M c3661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3661t_closed)⟩
noncomputable def c3662M : Machine 4 := unpackMachine4 8611349497
noncomputable def c3662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ffffbc330ffbcfd30f8ffe03c4cfcf3f0c3c00c3c30f0f0cfd
noncomputable def c3662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3662t⟩
theorem c3662t_closed : every (GhostNGram.checkLocal c3662M c3662S 1) c3662t.values = true := by
  decide +kernel
noncomputable def c3662 : VerifiedNonhalting4 := ⟨c3662M,
  GhostNGram.check_neverHalts c3662M c3662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3662t_closed)⟩
noncomputable def c3663M : Machine 4 := unpackMachine4 8739349497
noncomputable def c3663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc3e0ffbc3333f00f100c3c3030f0cfd
noncomputable def c3663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3663t⟩
theorem c3663t_closed : every (GhostNGram.checkLocal c3663M c3663S 1) c3663t.values = true := by
  decide +kernel
noncomputable def c3663 : VerifiedNonhalting4 := ⟨c3663M,
  GhostNGram.check_neverHalts c3663M c3663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3663t_closed)⟩
noncomputable def c3664M : Machine 4 := unpackMachine4 8803349497
noncomputable def c3664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc3e0ffbc3333f00f100c3c3030f0cfd
noncomputable def c3664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3664t⟩
theorem c3664t_closed : every (GhostNGram.checkLocal c3664M c3664S 1) c3664t.values = true := by
  decide +kernel
noncomputable def c3664 : VerifiedNonhalting4 := ⟨c3664M,
  GhostNGram.check_neverHalts c3664M c3664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3664t_closed)⟩
noncomputable def c3665M : Machine 4 := unpackMachine4 8867349497
noncomputable def c3665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7cfc03c7c3c00c3c3030f0cfc
noncomputable def c3665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fffef0cc3fe30f8cfef3f8ffe
noncomputable def c3665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3665tl c3665tr
noncomputable def c3665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3665t⟩
theorem c3665tl_closed : every (GhostNGram.checkLocal c3665M c3665S 1) c3665tl.values = true := by
  decide +kernel
theorem c3665tr_closed : every (GhostNGram.checkLocal c3665M c3665S 1) c3665tr.values = true := by
  decide +kernel
theorem c3665t_closed : every (GhostNGram.checkLocal c3665M c3665S 1) c3665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3665tl c3665tr (by decide +kernel) c3665tl_closed c3665tr_closed
noncomputable def c3665 : VerifiedNonhalting4 := ⟨c3665M,
  GhostNGram.check_neverHalts c3665M c3665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3665t_closed)⟩
noncomputable def c3666M : Machine 4 := unpackMachine4 8931349497
noncomputable def c3666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3e33f4ffd3ff0f3c33f00f130f3cf0ffc033000c3c30fcc033c
noncomputable def c3666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33ff0f333c3cfffcfcf33fcff330ffbc3333cfc0f
noncomputable def c3666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3666tl c3666tr
noncomputable def c3666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3666t⟩
theorem c3666tl_closed : every (GhostNGram.checkLocal c3666M c3666S 1) c3666tl.values = true := by
  decide +kernel
theorem c3666tr_closed : every (GhostNGram.checkLocal c3666M c3666S 1) c3666tr.values = true := by
  decide +kernel
theorem c3666t_closed : every (GhostNGram.checkLocal c3666M c3666S 1) c3666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3666tl c3666tr (by decide +kernel) c3666tl_closed c3666tr_closed
noncomputable def c3666 : VerifiedNonhalting4 := ⟨c3666M,
  GhostNGram.check_neverHalts c3666M c3666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3666t_closed)⟩
noncomputable def c3667M : Machine 4 := unpackMachine4 9059349497
noncomputable def c3667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3d03c4cf1f3c7c3c33f3c3000c303030f3cfc
noncomputable def c3667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f03c3fe3ffbffe03f8cfef3f4c3ef0fbcfe
noncomputable def c3667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3667tl c3667tr
noncomputable def c3667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3667t⟩
theorem c3667tl_closed : every (GhostNGram.checkLocal c3667M c3667S 1) c3667tl.values = true := by
  decide +kernel
theorem c3667tr_closed : every (GhostNGram.checkLocal c3667M c3667S 1) c3667tr.values = true := by
  decide +kernel
theorem c3667t_closed : every (GhostNGram.checkLocal c3667M c3667S 1) c3667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3667tl c3667tr (by decide +kernel) c3667tl_closed c3667tr_closed
noncomputable def c3667 : VerifiedNonhalting4 := ⟨c3667M,
  GhostNGram.check_neverHalts c3667M c3667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3667t_closed)⟩
noncomputable def c3668M : Machine 4 := unpackMachine4 9251349497
noncomputable def c3668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc3c4c3df0f4cfcf3f0c3c00c3c30f0f00f1
noncomputable def c3668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc0ffff8003c00c3fecff8cfe03fb0fef3f8ffe
noncomputable def c3668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3668tl c3668tr
noncomputable def c3668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3668t⟩
theorem c3668tl_closed : every (GhostNGram.checkLocal c3668M c3668S 1) c3668tl.values = true := by
  decide +kernel
theorem c3668tr_closed : every (GhostNGram.checkLocal c3668M c3668S 1) c3668tr.values = true := by
  decide +kernel
theorem c3668t_closed : every (GhostNGram.checkLocal c3668M c3668S 1) c3668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3668tl c3668tr (by decide +kernel) c3668tl_closed c3668tr_closed
noncomputable def c3668 : VerifiedNonhalting4 := ⟨c3668M,
  GhostNGram.check_neverHalts c3668M c3668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3668t_closed)⟩
noncomputable def c3669M : Machine 4 := unpackMachine4 9379349497
noncomputable def c3669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc0f30f80fe0ff80f130f4c3c00c3c3033f0cfd
noncomputable def c3669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3669t⟩
theorem c3669t_closed : every (GhostNGram.checkLocal c3669M c3669S 1) c3669t.values = true := by
  decide +kernel
noncomputable def c3669 : VerifiedNonhalting4 := ⟨c3669M,
  GhostNGram.check_neverHalts c3669M c3669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3669t_closed)⟩
noncomputable def c3670M : Machine 4 := unpackMachine4 9443349497
noncomputable def c3670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc0f30f80fe0ff80f130f4c3c00c3c3033f0cfd
noncomputable def c3670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3670t⟩
theorem c3670t_closed : every (GhostNGram.checkLocal c3670M c3670S 1) c3670t.values = true := by
  decide +kernel
noncomputable def c3670 : VerifiedNonhalting4 := ⟨c3670M,
  GhostNGram.check_neverHalts c3670M c3670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3670t_closed)⟩
noncomputable def c3671M : Machine 4 := unpackMachine4 9507349497
noncomputable def c3671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc0f30f80fe0ff80f130f4c3c00c3c3033f0cfd
noncomputable def c3671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3671t⟩
theorem c3671t_closed : every (GhostNGram.checkLocal c3671M c3671S 1) c3671t.values = true := by
  decide +kernel
noncomputable def c3671 : VerifiedNonhalting4 := ⟨c3671M,
  GhostNGram.check_neverHalts c3671M c3671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3671t_closed)⟩
noncomputable def c3672M : Machine 4 := unpackMachine4 9699349497
noncomputable def c3672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f130f7c3df0f0cfc00c3c3030f3cfc
noncomputable def c3672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3ffbffef0cfcfe30f80fe33f83fe
noncomputable def c3672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3672tl c3672tr
noncomputable def c3672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3672t⟩
theorem c3672tl_closed : every (GhostNGram.checkLocal c3672M c3672S 1) c3672tl.values = true := by
  decide +kernel
theorem c3672tr_closed : every (GhostNGram.checkLocal c3672M c3672S 1) c3672tr.values = true := by
  decide +kernel
theorem c3672t_closed : every (GhostNGram.checkLocal c3672M c3672S 1) c3672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3672tl c3672tr (by decide +kernel) c3672tl_closed c3672tr_closed
noncomputable def c3672 : VerifiedNonhalting4 := ⟨c3672M,
  GhostNGram.check_neverHalts c3672M c3672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3672t_closed)⟩
noncomputable def c3673M : Machine 4 := unpackMachine4 9891349497
noncomputable def c3673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f130f7c3df0f0cfc00c3c3030f3cfc
noncomputable def c3673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3ffbffef0cfcfe30f80fe33f83fe
noncomputable def c3673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3673tl c3673tr
noncomputable def c3673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3673t⟩
theorem c3673tl_closed : every (GhostNGram.checkLocal c3673M c3673S 1) c3673tl.values = true := by
  decide +kernel
theorem c3673tr_closed : every (GhostNGram.checkLocal c3673M c3673S 1) c3673tr.values = true := by
  decide +kernel
theorem c3673t_closed : every (GhostNGram.checkLocal c3673M c3673S 1) c3673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3673tl c3673tr (by decide +kernel) c3673tl_closed c3673tr_closed
noncomputable def c3673 : VerifiedNonhalting4 := ⟨c3673M,
  GhostNGram.check_neverHalts c3673M c3673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3673t_closed)⟩
noncomputable def c3674M : Machine 4 := unpackMachine4 10019349497
noncomputable def c3674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0f30f80fe0ff80f130f4c3c00c3c3033f0cfd
noncomputable def c3674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3674t⟩
theorem c3674t_closed : every (GhostNGram.checkLocal c3674M c3674S 1) c3674t.values = true := by
  decide +kernel
noncomputable def c3674 : VerifiedNonhalting4 := ⟨c3674M,
  GhostNGram.check_neverHalts c3674M c3674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3674t_closed)⟩
noncomputable def c3675M : Machine 4 := unpackMachine4 10083349497
noncomputable def c3675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0f30f80fe0ff80f130f4c3c00c3c3033f0cfd
noncomputable def c3675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3675t⟩
theorem c3675t_closed : every (GhostNGram.checkLocal c3675M c3675S 1) c3675t.values = true := by
  decide +kernel
noncomputable def c3675 : VerifiedNonhalting4 := ⟨c3675M,
  GhostNGram.check_neverHalts c3675M c3675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3675t_closed)⟩
noncomputable def c3676M : Machine 4 := unpackMachine4 10147349497
noncomputable def c3676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f130f7c3df0f0cfc00c3c3030f3cfc
noncomputable def c3676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3ffbffef0cfcfe30f80fe33f83fe
noncomputable def c3676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3676tl c3676tr
noncomputable def c3676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3676t⟩
theorem c3676tl_closed : every (GhostNGram.checkLocal c3676M c3676S 1) c3676tl.values = true := by
  decide +kernel
theorem c3676tr_closed : every (GhostNGram.checkLocal c3676M c3676S 1) c3676tr.values = true := by
  decide +kernel
theorem c3676t_closed : every (GhostNGram.checkLocal c3676M c3676S 1) c3676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3676tl c3676tr (by decide +kernel) c3676tl_closed c3676tr_closed
noncomputable def c3676 : VerifiedNonhalting4 := ⟨c3676M,
  GhostNGram.check_neverHalts c3676M c3676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3676t_closed)⟩
noncomputable def c3677M : Machine 4 := unpackMachine4 10275349497
noncomputable def c3677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc3e0ff80f100c3c3033f0cfd
noncomputable def c3677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3677t⟩
theorem c3677t_closed : every (GhostNGram.checkLocal c3677M c3677S 1) c3677t.values = true := by
  decide +kernel
noncomputable def c3677 : VerifiedNonhalting4 := ⟨c3677M,
  GhostNGram.check_neverHalts c3677M c3677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3677t_closed)⟩
noncomputable def c3678M : Machine 4 := unpackMachine4 11619349497
noncomputable def c3678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c3fe000c00f03c4cfd00c3c3033f0c3e
noncomputable def c3678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3678t⟩
theorem c3678t_closed : every (GhostNGram.checkLocal c3678M c3678S 1) c3678t.values = true := by
  decide +kernel
noncomputable def c3678 : VerifiedNonhalting4 := ⟨c3678M,
  GhostNGram.check_neverHalts c3678M c3678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3678t_closed)⟩
noncomputable def c3679M : Machine 4 := unpackMachine4 11811349497
noncomputable def c3679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c3fe000c00f03c4cfd00c3c3033f0c3e
noncomputable def c3679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3679t⟩
theorem c3679t_closed : every (GhostNGram.checkLocal c3679M c3679S 1) c3679t.values = true := by
  decide +kernel
noncomputable def c3679 : VerifiedNonhalting4 := ⟨c3679M,
  GhostNGram.check_neverHalts c3679M c3679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3679t_closed)⟩
noncomputable def c3680M : Machine 4 := unpackMachine4 11939349497
noncomputable def c3680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c3fe000c00f03c4cfd00c3c3033f0c3e
noncomputable def c3680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3680t⟩
theorem c3680t_closed : every (GhostNGram.checkLocal c3680M c3680S 1) c3680t.values = true := by
  decide +kernel
noncomputable def c3680 : VerifiedNonhalting4 := ⟨c3680M,
  GhostNGram.check_neverHalts c3680M c3680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3680t_closed)⟩
noncomputable def c3681M : Machine 4 := unpackMachine4 12131349497
noncomputable def c3681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c3fe000c00f03c4cfd00c3c3033f0c3e
noncomputable def c3681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3681t⟩
theorem c3681t_closed : every (GhostNGram.checkLocal c3681M c3681S 1) c3681t.values = true := by
  decide +kernel
noncomputable def c3681 : VerifiedNonhalting4 := ⟨c3681M,
  GhostNGram.check_neverHalts c3681M c3681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3681t_closed)⟩
noncomputable def c3682M : Machine 4 := unpackMachine4 12451349497
noncomputable def c3682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8cfdf3f7cfc00c3c3033f00f1
noncomputable def c3682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cc333ffbffe00cfc33
noncomputable def c3682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3682tl c3682tr
noncomputable def c3682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3682t⟩
theorem c3682tl_closed : every (GhostNGram.checkLocal c3682M c3682S 1) c3682tl.values = true := by
  decide +kernel
theorem c3682tr_closed : every (GhostNGram.checkLocal c3682M c3682S 1) c3682tr.values = true := by
  decide +kernel
theorem c3682t_closed : every (GhostNGram.checkLocal c3682M c3682S 1) c3682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3682tl c3682tr (by decide +kernel) c3682tl_closed c3682tr_closed
noncomputable def c3682 : VerifiedNonhalting4 := ⟨c3682M,
  GhostNGram.check_neverHalts c3682M c3682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3682t_closed)⟩
noncomputable def c3683M : Machine 4 := unpackMachine4 12579349497
noncomputable def c3683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f10fc4cfdf0f0cfc00c3c3003c3cfc
noncomputable def c3683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0cc00f303fffe33f83fe3ff8033
noncomputable def c3683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3683tl c3683tr
noncomputable def c3683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3683t⟩
theorem c3683tl_closed : every (GhostNGram.checkLocal c3683M c3683S 1) c3683tl.values = true := by
  decide +kernel
theorem c3683tr_closed : every (GhostNGram.checkLocal c3683M c3683S 1) c3683tr.values = true := by
  decide +kernel
theorem c3683t_closed : every (GhostNGram.checkLocal c3683M c3683S 1) c3683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3683tl c3683tr (by decide +kernel) c3683tl_closed c3683tr_closed
noncomputable def c3683 : VerifiedNonhalting4 := ⟨c3683M,
  GhostNGram.check_neverHalts c3683M c3683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3683t_closed)⟩
noncomputable def c3684M : Machine 4 := unpackMachine4 12643349497
noncomputable def c3684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c3fe00cc00f03c4cfd00c3c3033f0c3e
noncomputable def c3684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3684t⟩
theorem c3684t_closed : every (GhostNGram.checkLocal c3684M c3684S 1) c3684t.values = true := by
  decide +kernel
noncomputable def c3684 : VerifiedNonhalting4 := ⟨c3684M,
  GhostNGram.check_neverHalts c3684M c3684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3684t_closed)⟩
noncomputable def c3685M : Machine 4 := unpackMachine4 12771349497
noncomputable def c3685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffd30f8ffc03c4cfdf3c3ff000c3c30fcc0cfc
noncomputable def c3685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0f0fcc00f0ff803303ccc0f
noncomputable def c3685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3685tl c3685tr
noncomputable def c3685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3685t⟩
theorem c3685tl_closed : every (GhostNGram.checkLocal c3685M c3685S 1) c3685tl.values = true := by
  decide +kernel
theorem c3685tr_closed : every (GhostNGram.checkLocal c3685M c3685S 1) c3685tr.values = true := by
  decide +kernel
theorem c3685t_closed : every (GhostNGram.checkLocal c3685M c3685S 1) c3685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3685tl c3685tr (by decide +kernel) c3685tl_closed c3685tr_closed
noncomputable def c3685 : VerifiedNonhalting4 := ⟨c3685M,
  GhostNGram.check_neverHalts c3685M c3685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3685t_closed)⟩
noncomputable def c3686M : Machine 4 := unpackMachine4 14115349497
noncomputable def c3686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc3f30f83fe3ff80f133f4cfc00c3c30f3f3cfd
noncomputable def c3686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3686t⟩
theorem c3686t_closed : every (GhostNGram.checkLocal c3686M c3686S 1) c3686t.values = true := by
  decide +kernel
noncomputable def c3686 : VerifiedNonhalting4 := ⟨c3686M,
  GhostNGram.check_neverHalts c3686M c3686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3686t_closed)⟩
noncomputable def c3687M : Machine 4 := unpackMachine4 15395509497
noncomputable def c3687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c40f133c4cfc00c3030f0c3cfc
noncomputable def c3687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcffefffbc3ef3f7c0230f83fe
noncomputable def c3687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3687tl c3687tr
noncomputable def c3687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3687t⟩
theorem c3687tl_closed : every (GhostNGram.checkLocal c3687M c3687S 1) c3687tl.values = true := by
  decide +kernel
theorem c3687tr_closed : every (GhostNGram.checkLocal c3687M c3687S 1) c3687tr.values = true := by
  decide +kernel
theorem c3687t_closed : every (GhostNGram.checkLocal c3687M c3687S 1) c3687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3687tl c3687tr (by decide +kernel) c3687tl_closed c3687tr_closed
noncomputable def c3687 : VerifiedNonhalting4 := ⟨c3687M,
  GhostNGram.check_neverHalts c3687M c3687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3687t_closed)⟩
noncomputable def c3688M : Machine 4 := unpackMachine4 15395669497
noncomputable def c3688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1c3c7cfc00c3c3033f3031
noncomputable def c3688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcffefff83fe300bc0230fb3fe
noncomputable def c3688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3688tl c3688tr
noncomputable def c3688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3688t⟩
theorem c3688tl_closed : every (GhostNGram.checkLocal c3688M c3688S 1) c3688tl.values = true := by
  decide +kernel
theorem c3688tr_closed : every (GhostNGram.checkLocal c3688M c3688S 1) c3688tr.values = true := by
  decide +kernel
theorem c3688t_closed : every (GhostNGram.checkLocal c3688M c3688S 1) c3688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3688tl c3688tr (by decide +kernel) c3688tl_closed c3688tr_closed
noncomputable def c3688 : VerifiedNonhalting4 := ⟨c3688M,
  GhostNGram.check_neverHalts c3688M c3688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3688t_closed)⟩
noncomputable def c3689M : Machine 4 := unpackMachine4 15395829497
noncomputable def c3689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f7cfc00c3c3033f3c31
noncomputable def c3689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcffefff83fec00bc0230fb3fe
noncomputable def c3689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c3689tl c3689tr
noncomputable def c3689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3689t⟩
theorem c3689tl_closed : every (GhostNGram.checkLocal c3689M c3689S 1) c3689tl.values = true := by
  decide +kernel
theorem c3689tr_closed : every (GhostNGram.checkLocal c3689M c3689S 1) c3689tr.values = true := by
  decide +kernel
theorem c3689t_closed : every (GhostNGram.checkLocal c3689M c3689S 1) c3689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c3689tl c3689tr (by decide +kernel) c3689tl_closed c3689tr_closed
noncomputable def c3689 : VerifiedNonhalting4 := ⟨c3689M,
  GhostNGram.check_neverHalts c3689M c3689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3689t_closed)⟩
noncomputable def c3690M : Machine 4 := unpackMachine4 15396629497
noncomputable def c3690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f3ffbffef0fbc0230f83fe33f7c3103c4cfc00c3c30f3f3cfd
noncomputable def c3690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3690t⟩
theorem c3690t_closed : every (GhostNGram.checkLocal c3690M c3690S 1) c3690t.values = true := by
  decide +kernel
noncomputable def c3690 : VerifiedNonhalting4 := ⟨c3690M,
  GhostNGram.check_neverHalts c3690M c3690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3690t_closed)⟩
noncomputable def c3691M : Machine 4 := unpackMachine4 15396789497
noncomputable def c3691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ffff8c3f0ffbc0230f8ffe33f7c3103c4cfc00c3c30f3f3cfd
noncomputable def c3691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3691t⟩
theorem c3691t_closed : every (GhostNGram.checkLocal c3691M c3691S 1) c3691t.values = true := by
  decide +kernel
noncomputable def c3691 : VerifiedNonhalting4 := ⟨c3691M,
  GhostNGram.check_neverHalts c3691M c3691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3691t_closed)⟩
noncomputable def c3692M : Machine 4 := unpackMachine4 15397109497
noncomputable def c3692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc3f0ffbc3230f8ffe33f7c3103c4cfc00c3c30f3f3cfd
noncomputable def c3692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3692t⟩
theorem c3692t_closed : every (GhostNGram.checkLocal c3692M c3692S 1) c3692t.values = true := by
  decide +kernel
noncomputable def c3692 : VerifiedNonhalting4 := ⟨c3692M,
  GhostNGram.check_neverHalts c3692M c3692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3692t_closed)⟩
noncomputable def c3693M : Machine 4 := unpackMachine4 15397269497
noncomputable def c3693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc3f0ffbc3230f8ffe33f7c3103c4cfc00c3c30f3f3cfd
noncomputable def c3693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3693t⟩
theorem c3693t_closed : every (GhostNGram.checkLocal c3693M c3693S 1) c3693t.values = true := by
  decide +kernel
noncomputable def c3693 : VerifiedNonhalting4 := ⟨c3693M,
  GhostNGram.check_neverHalts c3693M c3693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3693t_closed)⟩
noncomputable def c3694M : Machine 4 := unpackMachine4 15397429497
noncomputable def c3694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc3f0ffbc3230f8ffe33f7c3103c4cfc00c3c30f3f3cfd
noncomputable def c3694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3694t⟩
theorem c3694t_closed : every (GhostNGram.checkLocal c3694M c3694S 1) c3694t.values = true := by
  decide +kernel
noncomputable def c3694 : VerifiedNonhalting4 := ⟨c3694M,
  GhostNGram.check_neverHalts c3694M c3694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3694t_closed)⟩
noncomputable def c3695M : Machine 4 := unpackMachine4 15397909497
noncomputable def c3695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc3f0ffbc3230f8ffe33f7c3103c4cfc00c3c30f3f3cfd
noncomputable def c3695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3695t⟩
theorem c3695t_closed : every (GhostNGram.checkLocal c3695M c3695S 1) c3695t.values = true := by
  decide +kernel
noncomputable def c3695 : VerifiedNonhalting4 := ⟨c3695M,
  GhostNGram.check_neverHalts c3695M c3695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3695t_closed)⟩
noncomputable def c3696M : Machine 4 := unpackMachine4 15398069497
noncomputable def c3696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc3f0ffbc3230f8ffe33f7c3103c4cfc00c3c30f3f3cfd
noncomputable def c3696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3696t⟩
theorem c3696t_closed : every (GhostNGram.checkLocal c3696M c3696S 1) c3696t.values = true := by
  decide +kernel
noncomputable def c3696 : VerifiedNonhalting4 := ⟨c3696M,
  GhostNGram.check_neverHalts c3696M c3696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3696t_closed)⟩
noncomputable def c3697M : Machine 4 := unpackMachine4 16675509497
noncomputable def c3697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c4cfc00c3030f0c3cfc
noncomputable def c3697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcffefffbc3ef3f7c0230f83fe
noncomputable def c3697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3697tl c3697tr
noncomputable def c3697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3697t⟩
theorem c3697tl_closed : every (GhostNGram.checkLocal c3697M c3697S 1) c3697tl.values = true := by
  decide +kernel
theorem c3697tr_closed : every (GhostNGram.checkLocal c3697M c3697S 1) c3697tr.values = true := by
  decide +kernel
theorem c3697t_closed : every (GhostNGram.checkLocal c3697M c3697S 1) c3697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3697tl c3697tr (by decide +kernel) c3697tl_closed c3697tr_closed
noncomputable def c3697 : VerifiedNonhalting4 := ⟨c3697M,
  GhostNGram.check_neverHalts c3697M c3697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3697t_closed)⟩
noncomputable def c3698M : Machine 4 := unpackMachine4 16675669497
noncomputable def c3698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1c3c7cfc00c3c3033f3031
noncomputable def c3698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcffefff83fe300bc0230fb3fe
noncomputable def c3698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3698tl c3698tr
noncomputable def c3698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3698t⟩
theorem c3698tl_closed : every (GhostNGram.checkLocal c3698M c3698S 1) c3698tl.values = true := by
  decide +kernel
theorem c3698tr_closed : every (GhostNGram.checkLocal c3698M c3698S 1) c3698tr.values = true := by
  decide +kernel
theorem c3698t_closed : every (GhostNGram.checkLocal c3698M c3698S 1) c3698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3698tl c3698tr (by decide +kernel) c3698tl_closed c3698tr_closed
noncomputable def c3698 : VerifiedNonhalting4 := ⟨c3698M,
  GhostNGram.check_neverHalts c3698M c3698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3698t_closed)⟩
noncomputable def c3699M : Machine 4 := unpackMachine4 16675829497
noncomputable def c3699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f7cfc00c3c3033f00f1
noncomputable def c3699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcffefff83fec00bc0230fb3fe
noncomputable def c3699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c3699tl c3699tr
noncomputable def c3699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3699t⟩
theorem c3699tl_closed : every (GhostNGram.checkLocal c3699M c3699S 1) c3699tl.values = true := by
  decide +kernel
theorem c3699tr_closed : every (GhostNGram.checkLocal c3699M c3699S 1) c3699tr.values = true := by
  decide +kernel
theorem c3699t_closed : every (GhostNGram.checkLocal c3699M c3699S 1) c3699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c3699tl c3699tr (by decide +kernel) c3699tl_closed c3699tr_closed
noncomputable def c3699 : VerifiedNonhalting4 := ⟨c3699M,
  GhostNGram.check_neverHalts c3699M c3699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3699t_closed)⟩
noncomputable def c3700M : Machine 4 := unpackMachine4 16676629497
noncomputable def c3700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc3f0ff8c3ef0f8ffef3f40f133f4cfc00c3c30f3f3c02
noncomputable def c3700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3700t⟩
theorem c3700t_closed : every (GhostNGram.checkLocal c3700M c3700S 1) c3700t.values = true := by
  decide +kernel
noncomputable def c3700 : VerifiedNonhalting4 := ⟨c3700M,
  GhostNGram.check_neverHalts c3700M c3700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3700t_closed)⟩
noncomputable def c3701M : Machine 4 := unpackMachine4 16676789497
noncomputable def c3701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f3ff8c3e0ffbffef3f40f133f4cfc00c3c30f3f3c02
noncomputable def c3701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3701t⟩
theorem c3701t_closed : every (GhostNGram.checkLocal c3701M c3701S 1) c3701t.values = true := by
  decide +kernel
noncomputable def c3701 : VerifiedNonhalting4 := ⟨c3701M,
  GhostNGram.check_neverHalts c3701M c3701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3701t_closed)⟩
noncomputable def c3702M : Machine 4 := unpackMachine4 16677109497
noncomputable def c3702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef0fc3fef0c8c3e3ff80f133f4cfc00c3c30f3f3cfd
noncomputable def c3702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3702t⟩
theorem c3702t_closed : every (GhostNGram.checkLocal c3702M c3702S 1) c3702t.values = true := by
  decide +kernel
noncomputable def c3702 : VerifiedNonhalting4 := ⟨c3702M,
  GhostNGram.check_neverHalts c3702M c3702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3702t_closed)⟩
noncomputable def c3703M : Machine 4 := unpackMachine4 16677269497
noncomputable def c3703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc3f0ffbc3230f8ffe33f7c3103c4cfc00c3c30f3f3cfd
noncomputable def c3703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3703t⟩
theorem c3703t_closed : every (GhostNGram.checkLocal c3703M c3703S 1) c3703t.values = true := by
  decide +kernel
noncomputable def c3703 : VerifiedNonhalting4 := ⟨c3703M,
  GhostNGram.check_neverHalts c3703M c3703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3703t_closed)⟩
noncomputable def c3704M : Machine 4 := unpackMachine4 16677429497
noncomputable def c3704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef0fc3fef0c8c3e3ff80f133f4cfc00c3c30f3f3cfd
noncomputable def c3704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3704t⟩
theorem c3704t_closed : every (GhostNGram.checkLocal c3704M c3704S 1) c3704t.values = true := by
  decide +kernel
noncomputable def c3704 : VerifiedNonhalting4 := ⟨c3704M,
  GhostNGram.check_neverHalts c3704M c3704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3704t_closed)⟩
noncomputable def c3705M : Machine 4 := unpackMachine4 16677909497
noncomputable def c3705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef0fc3fef0c8c3e3ff80f133f4cfc00c3c30f3f3cfd
noncomputable def c3705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3705t⟩
theorem c3705t_closed : every (GhostNGram.checkLocal c3705M c3705S 1) c3705t.values = true := by
  decide +kernel
noncomputable def c3705 : VerifiedNonhalting4 := ⟨c3705M,
  GhostNGram.check_neverHalts c3705M c3705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3705t_closed)⟩
noncomputable def c3706M : Machine 4 := unpackMachine4 16678069497
noncomputable def c3706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef0fc3fef0c8c3e3ff80f133f4cfc00c3c30f3f3cfd
noncomputable def c3706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3706t⟩
theorem c3706t_closed : every (GhostNGram.checkLocal c3706M c3706S 1) c3706t.values = true := by
  decide +kernel
noncomputable def c3706 : VerifiedNonhalting4 := ⟨c3706M,
  GhostNGram.check_neverHalts c3706M c3706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3706t_closed)⟩
noncomputable def c3707M : Machine 4 := unpackMachine4 16678389497
noncomputable def c3707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fcffef0f83fefffbc3233f7cfdf3f0030f0c0cfc03c4c3e
noncomputable def c3707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3707t⟩
theorem c3707t_closed : every (GhostNGram.checkLocal c3707M c3707S 1) c3707t.values = true := by
  decide +kernel
noncomputable def c3707 : VerifiedNonhalting4 := ⟨c3707M,
  GhostNGram.check_neverHalts c3707M c3707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3707t_closed)⟩
noncomputable def c3708M : Machine 4 := unpackMachine4 18019349497
noncomputable def c3708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c4cfc00c3030f0c3cfc
noncomputable def c3708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffffef00c3fef3f4c3ef0f8ffe
noncomputable def c3708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3708tl c3708tr
noncomputable def c3708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3708t⟩
theorem c3708tl_closed : every (GhostNGram.checkLocal c3708M c3708S 1) c3708tl.values = true := by
  decide +kernel
theorem c3708tr_closed : every (GhostNGram.checkLocal c3708M c3708S 1) c3708tr.values = true := by
  decide +kernel
theorem c3708t_closed : every (GhostNGram.checkLocal c3708M c3708S 1) c3708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3708tl c3708tr (by decide +kernel) c3708tl_closed c3708tr_closed
noncomputable def c3708 : VerifiedNonhalting4 := ⟨c3708M,
  GhostNGram.check_neverHalts c3708M c3708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3708t_closed)⟩
noncomputable def c3709M : Machine 4 := unpackMachine4 18211349497
noncomputable def c3709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f7cfc00c3c3033f00f1
noncomputable def c3709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff003f00fffe0ffb3fe3ff8003
noncomputable def c3709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3709tl c3709tr
noncomputable def c3709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3709t⟩
theorem c3709tl_closed : every (GhostNGram.checkLocal c3709M c3709S 1) c3709tl.values = true := by
  decide +kernel
theorem c3709tr_closed : every (GhostNGram.checkLocal c3709M c3709S 1) c3709tr.values = true := by
  decide +kernel
theorem c3709t_closed : every (GhostNGram.checkLocal c3709M c3709S 1) c3709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3709tl c3709tr (by decide +kernel) c3709tl_closed c3709tr_closed
noncomputable def c3709 : VerifiedNonhalting4 := ⟨c3709M,
  GhostNGram.check_neverHalts c3709M c3709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3709t_closed)⟩
noncomputable def c3710M : Machine 4 := unpackMachine4 18339349497
noncomputable def c3710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ffffbc030ffbcfd30f8ffe03c4cfcf3f0c3c00c3c30f0f0cfd
noncomputable def c3710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3710t⟩
theorem c3710t_closed : every (GhostNGram.checkLocal c3710M c3710S 1) c3710t.values = true := by
  decide +kernel
noncomputable def c3710 : VerifiedNonhalting4 := ⟨c3710M,
  GhostNGram.check_neverHalts c3710M c3710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3710t_closed)⟩
noncomputable def c3711M : Machine 4 := unpackMachine4 18403349497
noncomputable def c3711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f130f7c3df0f0cfc00c3c3030f3cfc
noncomputable def c3711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3ffbffef00fcfe30f80fe33f83fe
noncomputable def c3711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3711tl c3711tr
noncomputable def c3711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3711t⟩
theorem c3711tl_closed : every (GhostNGram.checkLocal c3711M c3711S 1) c3711tl.values = true := by
  decide +kernel
theorem c3711tr_closed : every (GhostNGram.checkLocal c3711M c3711S 1) c3711tr.values = true := by
  decide +kernel
theorem c3711t_closed : every (GhostNGram.checkLocal c3711M c3711S 1) c3711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3711tl c3711tr (by decide +kernel) c3711tl_closed c3711tr_closed
noncomputable def c3711 : VerifiedNonhalting4 := ⟨c3711M,
  GhostNGram.check_neverHalts c3711M c3711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3711t_closed)⟩
noncomputable def c3712M : Machine 4 := unpackMachine4 18467349497
noncomputable def c3712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00fc3f3ffbc3e0ffbffef3f40f133f4cfc00c3c30f3f0c3e
noncomputable def c3712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3712t⟩
theorem c3712t_closed : every (GhostNGram.checkLocal c3712M c3712S 1) c3712t.values = true := by
  decide +kernel
noncomputable def c3712 : VerifiedNonhalting4 := ⟨c3712M,
  GhostNGram.check_neverHalts c3712M c3712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3712t_closed)⟩
noncomputable def c3713M : Machine 4 := unpackMachine4 18531349497
noncomputable def c3713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ffff83fe3ffbc03f3f40f133f4cfc00c3c30f3f0c3e
noncomputable def c3713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3713t⟩
theorem c3713t_closed : every (GhostNGram.checkLocal c3713M c3713S 1) c3713t.values = true := by
  decide +kernel
noncomputable def c3713 : VerifiedNonhalting4 := ⟨c3713M,
  GhostNGram.check_neverHalts c3713M c3713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3713t_closed)⟩
noncomputable def c3714M : Machine 4 := unpackMachine4 18659349497
noncomputable def c3714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fcffe30f83fefff80f133f4cfc00c3c30f3f3cfd
noncomputable def c3714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3714t⟩
theorem c3714t_closed : every (GhostNGram.checkLocal c3714M c3714S 1) c3714t.values = true := by
  decide +kernel
noncomputable def c3714 : VerifiedNonhalting4 := ⟨c3714M,
  GhostNGram.check_neverHalts c3714M c3714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3714t_closed)⟩
noncomputable def c3715M : Machine 4 := unpackMachine4 18851349497
noncomputable def c3715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fcffe30f83fefff80f133f4cfc00c3c30f3f3cfd
noncomputable def c3715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3715t⟩
theorem c3715t_closed : every (GhostNGram.checkLocal c3715M c3715S 1) c3715t.values = true := by
  decide +kernel
noncomputable def c3715 : VerifiedNonhalting4 := ⟨c3715M,
  GhostNGram.check_neverHalts c3715M c3715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3715t_closed)⟩
noncomputable def c3716M : Machine 4 := unpackMachine4 18979349497
noncomputable def c3716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fcffe30f83fefff80f133f4cfc00c3c30f3f3cfd
noncomputable def c3716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3716t⟩
theorem c3716t_closed : every (GhostNGram.checkLocal c3716M c3716S 1) c3716t.values = true := by
  decide +kernel
noncomputable def c3716 : VerifiedNonhalting4 := ⟨c3716M,
  GhostNGram.check_neverHalts c3716M c3716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3716t_closed)⟩
noncomputable def c3717M : Machine 4 := unpackMachine4 19043349497
noncomputable def c3717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fcffe30f83fefff80f133f4cfc00c3c30f3f3cfd
noncomputable def c3717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3717t⟩
theorem c3717t_closed : every (GhostNGram.checkLocal c3717M c3717S 1) c3717t.values = true := by
  decide +kernel
noncomputable def c3717 : VerifiedNonhalting4 := ⟨c3717M,
  GhostNGram.check_neverHalts c3717M c3717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3717t_closed)⟩
noncomputable def c3718M : Machine 4 := unpackMachine4 19107349497
noncomputable def c3718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffffef0cc3fe33fbcfe3ffbcfd03c4cfd33f0030f0c3c3cf3f0c3e
noncomputable def c3718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3718t⟩
theorem c3718t_closed : every (GhostNGram.checkLocal c3718M c3718S 1) c3718t.values = true := by
  decide +kernel
noncomputable def c3718 : VerifiedNonhalting4 := ⟨c3718M,
  GhostNGram.check_neverHalts c3718M c3718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3718t_closed)⟩
noncomputable def c3719M : Machine 4 := unpackMachine4 19171349497
noncomputable def c3719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfffff83fe3ffbc33f3f40f133f4cfc00c3c30f3f0c3e
noncomputable def c3719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3719t⟩
theorem c3719t_closed : every (GhostNGram.checkLocal c3719M c3719S 1) c3719t.values = true := by
  decide +kernel
noncomputable def c3719 : VerifiedNonhalting4 := ⟨c3719M,
  GhostNGram.check_neverHalts c3719M c3719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3719t_closed)⟩
noncomputable def c3720M : Machine 4 := unpackMachine4 20515349497
noncomputable def c3720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc3e0ff80f100c3c3033f0cfd
noncomputable def c3720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3720t⟩
theorem c3720t_closed : every (GhostNGram.checkLocal c3720M c3720S 1) c3720t.values = true := by
  decide +kernel
noncomputable def c3720 : VerifiedNonhalting4 := ⟨c3720M,
  GhostNGram.check_neverHalts c3720M c3720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3720t_closed)⟩
noncomputable def c3721M : Machine 4 := unpackMachine4 21795349497
noncomputable def c3721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc3e0ff80f100c3c3033f0cfd
noncomputable def c3721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3721t⟩
theorem c3721t_closed : every (GhostNGram.checkLocal c3721M c3721S 1) c3721t.values = true := by
  decide +kernel
noncomputable def c3721 : VerifiedNonhalting4 := ⟨c3721M,
  GhostNGram.check_neverHalts c3721M c3721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3721t_closed)⟩
noncomputable def c3722M : Machine 4 := unpackMachine4 23139349497
noncomputable def c3722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f133c7cf1f0f0cfc00c3030f0c3cfc
noncomputable def c3722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3ffbffef00fcfe30fbc3e33f83fe
noncomputable def c3722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3722tl c3722tr
noncomputable def c3722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3722t⟩
theorem c3722tl_closed : every (GhostNGram.checkLocal c3722M c3722S 1) c3722tl.values = true := by
  decide +kernel
theorem c3722tr_closed : every (GhostNGram.checkLocal c3722M c3722S 1) c3722tr.values = true := by
  decide +kernel
theorem c3722t_closed : every (GhostNGram.checkLocal c3722M c3722S 1) c3722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3722tl c3722tr (by decide +kernel) c3722tl_closed c3722tr_closed
noncomputable def c3722 : VerifiedNonhalting4 := ⟨c3722M,
  GhostNGram.check_neverHalts c3722M c3722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3722t_closed)⟩
noncomputable def c3723M : Machine 4 := unpackMachine4 23331349497
noncomputable def c3723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fb0f133f7cfd33f3cfc00c3c30f0f00f1
noncomputable def c3723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f000f003f00cffef3f83fecffbffe
noncomputable def c3723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3723tl c3723tr
noncomputable def c3723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3723t⟩
theorem c3723tl_closed : every (GhostNGram.checkLocal c3723M c3723S 1) c3723tl.values = true := by
  decide +kernel
theorem c3723tr_closed : every (GhostNGram.checkLocal c3723M c3723S 1) c3723tr.values = true := by
  decide +kernel
theorem c3723t_closed : every (GhostNGram.checkLocal c3723M c3723S 1) c3723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3723tl c3723tr (by decide +kernel) c3723tl_closed c3723tr_closed
noncomputable def c3723 : VerifiedNonhalting4 := ⟨c3723M,
  GhostNGram.check_neverHalts c3723M c3723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3723t_closed)⟩
noncomputable def c3724M : Machine 4 := unpackMachine4 23459349497
noncomputable def c3724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7cfc03c7c3c00c3c3030f0cfc
noncomputable def c3724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffffef00c3fe30f8cfef3f8ffe
noncomputable def c3724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3724tl c3724tr
noncomputable def c3724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3724t⟩
theorem c3724tl_closed : every (GhostNGram.checkLocal c3724M c3724S 1) c3724tl.values = true := by
  decide +kernel
theorem c3724tr_closed : every (GhostNGram.checkLocal c3724M c3724S 1) c3724tr.values = true := by
  decide +kernel
theorem c3724t_closed : every (GhostNGram.checkLocal c3724M c3724S 1) c3724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3724tl c3724tr (by decide +kernel) c3724tl_closed c3724tr_closed
noncomputable def c3724 : VerifiedNonhalting4 := ⟨c3724M,
  GhostNGram.check_neverHalts c3724M c3724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3724t_closed)⟩
noncomputable def c3725M : Machine 4 := unpackMachine4 23523349497
noncomputable def c3725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f130f7c3df0f0cfc00c3c3030f3cfc
noncomputable def c3725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3ffbffef00fcfe30f80fe33f83fe
noncomputable def c3725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3725tl c3725tr
noncomputable def c3725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3725t⟩
theorem c3725tl_closed : every (GhostNGram.checkLocal c3725M c3725S 1) c3725tl.values = true := by
  decide +kernel
theorem c3725tr_closed : every (GhostNGram.checkLocal c3725M c3725S 1) c3725tr.values = true := by
  decide +kernel
theorem c3725t_closed : every (GhostNGram.checkLocal c3725M c3725S 1) c3725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3725tl c3725tr (by decide +kernel) c3725tl_closed c3725tr_closed
noncomputable def c3725 : VerifiedNonhalting4 := ⟨c3725M,
  GhostNGram.check_neverHalts c3725M c3725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3725t_closed)⟩
noncomputable def c3726M : Machine 4 := unpackMachine4 23587349497
noncomputable def c3726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40f133f4cfc00c3c30f0f3cfc
noncomputable def c3726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffffef00c3fef0f8cfef3f8ffe
noncomputable def c3726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3726tl c3726tr
noncomputable def c3726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3726t⟩
theorem c3726tl_closed : every (GhostNGram.checkLocal c3726M c3726S 1) c3726tl.values = true := by
  decide +kernel
theorem c3726tr_closed : every (GhostNGram.checkLocal c3726M c3726S 1) c3726tr.values = true := by
  decide +kernel
theorem c3726t_closed : every (GhostNGram.checkLocal c3726M c3726S 1) c3726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3726tl c3726tr (by decide +kernel) c3726tl_closed c3726tr_closed
noncomputable def c3726 : VerifiedNonhalting4 := ⟨c3726M,
  GhostNGram.check_neverHalts c3726M c3726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3726t_closed)⟩
noncomputable def c3727M : Machine 4 := unpackMachine4 23651349497
noncomputable def c3727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf3f00f133f7c3c00c3c3030f0cfc
noncomputable def c3727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffffbc0330fc3fe03f8cfef3f8ffe
noncomputable def c3727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3727tl c3727tr
noncomputable def c3727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3727t⟩
theorem c3727tl_closed : every (GhostNGram.checkLocal c3727M c3727S 1) c3727tl.values = true := by
  decide +kernel
theorem c3727tr_closed : every (GhostNGram.checkLocal c3727M c3727S 1) c3727tr.values = true := by
  decide +kernel
theorem c3727t_closed : every (GhostNGram.checkLocal c3727M c3727S 1) c3727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3727tl c3727tr (by decide +kernel) c3727tl_closed c3727tr_closed
noncomputable def c3727 : VerifiedNonhalting4 := ⟨c3727M,
  GhostNGram.check_neverHalts c3727M c3727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3727t_closed)⟩
noncomputable def c3728M : Machine 4 := unpackMachine4 23779349497
noncomputable def c3728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffffef0cc3fe33fbcfe3ffbcfd03c4cfd33f0030f0c3c3cf3f0c3e
noncomputable def c3728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3728t⟩
theorem c3728t_closed : every (GhostNGram.checkLocal c3728M c3728S 1) c3728t.values = true := by
  decide +kernel
noncomputable def c3728 : VerifiedNonhalting4 := ⟨c3728M,
  GhostNGram.check_neverHalts c3728M c3728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3728t_closed)⟩
noncomputable def c3729M : Machine 4 := unpackMachine4 23971349497
noncomputable def c3729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffffef0cc3fe33fbcfe3ffbcfd03c4cfd33f0030f0c3c3cf3f0c3e
noncomputable def c3729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3729t⟩
theorem c3729t_closed : every (GhostNGram.checkLocal c3729M c3729S 1) c3729t.values = true := by
  decide +kernel
noncomputable def c3729 : VerifiedNonhalting4 := ⟨c3729M,
  GhostNGram.check_neverHalts c3729M c3729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3729t_closed)⟩
noncomputable def c3730M : Machine 4 := unpackMachine4 24099349497
noncomputable def c3730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffffef0cc3fe33fbcfe3ffbcfd03c4cfd33f0030f0c3c3cf3f0c3e
noncomputable def c3730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3730t⟩
theorem c3730t_closed : every (GhostNGram.checkLocal c3730M c3730S 1) c3730t.values = true := by
  decide +kernel
noncomputable def c3730 : VerifiedNonhalting4 := ⟨c3730M,
  GhostNGram.check_neverHalts c3730M c3730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3730t_closed)⟩
noncomputable def c3731M : Machine 4 := unpackMachine4 24163349497
noncomputable def c3731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffffef0cc3fe33fbcfe3ffbcfd03c4cfd33f0030f0c3c3cf3f0c3e
noncomputable def c3731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3731t⟩
theorem c3731t_closed : every (GhostNGram.checkLocal c3731M c3731S 1) c3731t.values = true := by
  decide +kernel
noncomputable def c3731 : VerifiedNonhalting4 := ⟨c3731M,
  GhostNGram.check_neverHalts c3731M c3731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3731t_closed)⟩
noncomputable def c3732M : Machine 4 := unpackMachine4 24227349497
noncomputable def c3732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffffef0cc3fe33fbcfe3ffbcfd03c4cfd33f0030f0c3c3cf3f0c3e
noncomputable def c3732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3732t⟩
theorem c3732t_closed : every (GhostNGram.checkLocal c3732M c3732S 1) c3732t.values = true := by
  decide +kernel
noncomputable def c3732 : VerifiedNonhalting4 := ⟨c3732M,
  GhostNGram.check_neverHalts c3732M c3732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3732t_closed)⟩
noncomputable def c3733M : Machine 4 := unpackMachine4 24291349497
noncomputable def c3733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c4cfdf3f4cfc00c3c30f0f3cfc
noncomputable def c3733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c3733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3733tl c3733tr
noncomputable def c3733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3733t⟩
theorem c3733tl_closed : every (GhostNGram.checkLocal c3733M c3733S 1) c3733tl.values = true := by
  decide +kernel
theorem c3733tr_closed : every (GhostNGram.checkLocal c3733M c3733S 1) c3733tr.values = true := by
  decide +kernel
theorem c3733t_closed : every (GhostNGram.checkLocal c3733M c3733S 1) c3733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3733tl c3733tr (by decide +kernel) c3733tl_closed c3733tr_closed
noncomputable def c3733 : VerifiedNonhalting4 := ⟨c3733M,
  GhostNGram.check_neverHalts c3733M c3733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3733t_closed)⟩
noncomputable def c3734M : Machine 4 := unpackMachine4 24419349497
noncomputable def c3734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3ff00f133f4cfc00c3c3003f03fc
noncomputable def c3734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0f0cc3ff0fccff
noncomputable def c3734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3734tl c3734tr
noncomputable def c3734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3734t⟩
theorem c3734tl_closed : every (GhostNGram.checkLocal c3734M c3734S 1) c3734tl.values = true := by
  decide +kernel
theorem c3734tr_closed : every (GhostNGram.checkLocal c3734M c3734S 1) c3734tr.values = true := by
  decide +kernel
theorem c3734t_closed : every (GhostNGram.checkLocal c3734M c3734S 1) c3734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3734tl c3734tr (by decide +kernel) c3734tl_closed c3734tr_closed
noncomputable def c3734 : VerifiedNonhalting4 := ⟨c3734M,
  GhostNGram.check_neverHalts c3734M c3734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3734t_closed)⟩
noncomputable def c3735M : Machine 4 := unpackMachine4 24547349497
noncomputable def c3735t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff00ffc03fe03f0cf03f003c430fd000c0f0300c3f0303e
noncomputable def c3735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c3735t⟩
theorem c3735t_closed : every (GhostNGram.checkLocal c3735M c3735S 2) c3735t.values = true := by
  decide +kernel
noncomputable def c3735 : VerifiedNonhalting4 := ⟨c3735M,
  GhostNGram.check_neverHalts c3735M c3735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3735t_closed)⟩
noncomputable def c3736M : Machine 4 := unpackMachine4 24611349497
noncomputable def c3736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc3fe33f4c3e3ff0030f0c0cfc03c43c3
noncomputable def c3736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3736t⟩
theorem c3736t_closed : every (GhostNGram.checkLocal c3736M c3736S 1) c3736t.values = true := by
  decide +kernel
noncomputable def c3736 : VerifiedNonhalting4 := ⟨c3736M,
  GhostNGram.check_neverHalts c3736M c3736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3736t_closed)⟩
noncomputable def c3737M : Machine 4 := unpackMachine4 24739349497
noncomputable def c3737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd3ff4cfc3ff00f1fcc3cf000c3c300cc3ff0
noncomputable def c3737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fff3f3cf83fe0f0ccff
noncomputable def c3737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3737tl c3737tr
noncomputable def c3737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3737t⟩
theorem c3737tl_closed : every (GhostNGram.checkLocal c3737M c3737S 1) c3737tl.values = true := by
  decide +kernel
theorem c3737tr_closed : every (GhostNGram.checkLocal c3737M c3737S 1) c3737tr.values = true := by
  decide +kernel
theorem c3737t_closed : every (GhostNGram.checkLocal c3737M c3737S 1) c3737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3737tl c3737tr (by decide +kernel) c3737tl_closed c3737tr_closed
noncomputable def c3737 : VerifiedNonhalting4 := ⟨c3737M,
  GhostNGram.check_neverHalts c3737M c3737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3737t_closed)⟩
noncomputable def c3738M : Machine 4 := unpackMachine4 24931349497
noncomputable def c3738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffd30f8ffc03c4cfdf3c3ff000c3c30fcc0cfc
noncomputable def c3738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0f0fc3f0ff80030c0ff3f
noncomputable def c3738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3738tl c3738tr
noncomputable def c3738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3738t⟩
theorem c3738tl_closed : every (GhostNGram.checkLocal c3738M c3738S 1) c3738tl.values = true := by
  decide +kernel
theorem c3738tr_closed : every (GhostNGram.checkLocal c3738M c3738S 1) c3738tr.values = true := by
  decide +kernel
theorem c3738t_closed : every (GhostNGram.checkLocal c3738M c3738S 1) c3738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3738tl c3738tr (by decide +kernel) c3738tl_closed c3738tr_closed
noncomputable def c3738 : VerifiedNonhalting4 := ⟨c3738M,
  GhostNGram.check_neverHalts c3738M c3738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3738t_closed)⟩
noncomputable def c3739M : Machine 4 := unpackMachine4 25059349497
noncomputable def c3739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff30f80f133f4cfc00c3c303ff03fe
noncomputable def c3739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3739t⟩
theorem c3739t_closed : every (GhostNGram.checkLocal c3739M c3739S 1) c3739t.values = true := by
  decide +kernel
noncomputable def c3739 : VerifiedNonhalting4 := ⟨c3739M,
  GhostNGram.check_neverHalts c3739M c3739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3739t_closed)⟩
noncomputable def c3740M : Machine 4 := unpackMachine4 25123349497
noncomputable def c3740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fcc3e33f4ffd3ff0030f0c0cfc03c43fe
noncomputable def c3740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3740t⟩
theorem c3740t_closed : every (GhostNGram.checkLocal c3740M c3740S 1) c3740t.values = true := by
  decide +kernel
noncomputable def c3740 : VerifiedNonhalting4 := ⟨c3740M,
  GhostNGram.check_neverHalts c3740M c3740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3740t_closed)⟩
noncomputable def c3741M : Machine 4 := unpackMachine4 25187349497
noncomputable def c3741tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffe03fcc03fe0c3f4303e0cff8f3fc3fff030fc000c0f0303c3f000f1
noncomputable def c3741tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcffc0fff0fffc03ff0cffcf0fffc0fc30fffc3fcf3ff
noncomputable def c3741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61503) c3741tl c3741tr
noncomputable def c3741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3741t⟩
theorem c3741tl_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741tl.values = true := by
  decide +kernel
theorem c3741tr_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741tr.values = true := by
  decide +kernel
theorem c3741t_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61503) c3741tl c3741tr (by decide +kernel) c3741tl_closed c3741tr_closed
noncomputable def c3741 : VerifiedNonhalting4 := ⟨c3741M,
  GhostNGram.check_neverHalts c3741M c3741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3741t_closed)⟩
noncomputable def c3742M : Machine 4 := unpackMachine4 25251349497
noncomputable def c3742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff30f80f133f4cfc00c3c303ff03fe
noncomputable def c3742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3742t⟩
theorem c3742t_closed : every (GhostNGram.checkLocal c3742M c3742S 1) c3742t.values = true := by
  decide +kernel
noncomputable def c3742 : VerifiedNonhalting4 := ⟨c3742M,
  GhostNGram.check_neverHalts c3742M c3742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3742t_closed)⟩
noncomputable def c3743M : Machine 4 := unpackMachine4 25379349497
noncomputable def c3743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdfff00f10fc4cfcf3f03f000c3c30f0f0ffc
noncomputable def c3743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffc330fccffe33f83fefffbc3f
noncomputable def c3743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3743tl c3743tr
noncomputable def c3743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3743t⟩
theorem c3743tl_closed : every (GhostNGram.checkLocal c3743M c3743S 1) c3743tl.values = true := by
  decide +kernel
theorem c3743tr_closed : every (GhostNGram.checkLocal c3743M c3743S 1) c3743tr.values = true := by
  decide +kernel
theorem c3743t_closed : every (GhostNGram.checkLocal c3743M c3743S 1) c3743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3743tl c3743tr (by decide +kernel) c3743tl_closed c3743tr_closed
noncomputable def c3743 : VerifiedNonhalting4 := ⟨c3743M,
  GhostNGram.check_neverHalts c3743M c3743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3743t_closed)⟩
noncomputable def c3744M : Machine 4 := unpackMachine4 25443349497
noncomputable def c3744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f4c3e03c43f133f7cfc3ff3c3c00c3c3033f3ffc
noncomputable def c3744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc3f30ff8ffefffbc3f
noncomputable def c3744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3744tl c3744tr
noncomputable def c3744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3744t⟩
theorem c3744tl_closed : every (GhostNGram.checkLocal c3744M c3744S 1) c3744tl.values = true := by
  decide +kernel
theorem c3744tr_closed : every (GhostNGram.checkLocal c3744M c3744S 1) c3744tr.values = true := by
  decide +kernel
theorem c3744t_closed : every (GhostNGram.checkLocal c3744M c3744S 1) c3744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3744tl c3744tr (by decide +kernel) c3744tl_closed c3744tr_closed
noncomputable def c3744 : VerifiedNonhalting4 := ⟨c3744M,
  GhostNGram.check_neverHalts c3744M c3744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3744t_closed)⟩
noncomputable def c3745M : Machine 4 := unpackMachine4 25571349497
noncomputable def c3745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff30f80f133f4cfc00c3c303ff03fe
noncomputable def c3745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3745t⟩
theorem c3745t_closed : every (GhostNGram.checkLocal c3745M c3745S 1) c3745t.values = true := by
  decide +kernel
noncomputable def c3745 : VerifiedNonhalting4 := ⟨c3745M,
  GhostNGram.check_neverHalts c3745M c3745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3745t_closed)⟩
noncomputable def c3746M : Machine 4 := unpackMachine4 35349537
noncomputable def c3746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff8cfe0ff8cfd03c43f130f8ffcf3f03fcf0f0030f0c03f033f3ffc
noncomputable def c3746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3746t⟩
theorem c3746t_closed : every (GhostNGram.checkLocal c3746M c3746S 1) c3746t.values = true := by
  decide +kernel
noncomputable def c3746 : VerifiedNonhalting4 := ⟨c3746M,
  GhostNGram.check_neverHalts c3746M c3746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3746t_closed)⟩
noncomputable def c3747M : Machine 4 := unpackMachine4 3875989557
noncomputable def c3747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4ffc03c4c3c00c0c30f0c0cfc
noncomputable def c3747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3fe033cc3e0ff43c200f80fe
noncomputable def c3747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3747tl c3747tr
noncomputable def c3747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3747t⟩
theorem c3747tl_closed : every (GhostNGram.checkLocal c3747M c3747S 1) c3747tl.values = true := by
  decide +kernel
theorem c3747tr_closed : every (GhostNGram.checkLocal c3747M c3747S 1) c3747tr.values = true := by
  decide +kernel
theorem c3747t_closed : every (GhostNGram.checkLocal c3747M c3747S 1) c3747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3747tl c3747tr (by decide +kernel) c3747tl_closed c3747tr_closed
noncomputable def c3747 : VerifiedNonhalting4 := ⟨c3747M,
  GhostNGram.check_neverHalts c3747M c3747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3747t_closed)⟩
noncomputable def c3748M : Machine 4 := unpackMachine4 15395989557
noncomputable def c3748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f130f4cfc00c3c3030f0ffc
noncomputable def c3748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3fe03fcc3e0ff4ffd0f080fe
noncomputable def c3748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3748tl c3748tr
noncomputable def c3748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3748t⟩
theorem c3748tl_closed : every (GhostNGram.checkLocal c3748M c3748S 1) c3748tl.values = true := by
  decide +kernel
theorem c3748tr_closed : every (GhostNGram.checkLocal c3748M c3748S 1) c3748tr.values = true := by
  decide +kernel
theorem c3748t_closed : every (GhostNGram.checkLocal c3748M c3748S 1) c3748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3748tl c3748tr (by decide +kernel) c3748tl_closed c3748tr_closed
noncomputable def c3748 : VerifiedNonhalting4 := ⟨c3748M,
  GhostNGram.check_neverHalts c3748M c3748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3748t_closed)⟩
noncomputable def c3749M : Machine 4 := unpackMachine4 16675989557
noncomputable def c3749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c3749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe03fccfe3ff43c230f83fe
noncomputable def c3749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3749tl c3749tr
noncomputable def c3749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3749t⟩
theorem c3749tl_closed : every (GhostNGram.checkLocal c3749M c3749S 1) c3749tl.values = true := by
  decide +kernel
theorem c3749tr_closed : every (GhostNGram.checkLocal c3749M c3749S 1) c3749tr.values = true := by
  decide +kernel
theorem c3749t_closed : every (GhostNGram.checkLocal c3749M c3749S 1) c3749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3749tl c3749tr (by decide +kernel) c3749tl_closed c3749tr_closed
noncomputable def c3749 : VerifiedNonhalting4 := ⟨c3749M,
  GhostNGram.check_neverHalts c3749M c3749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3749t_closed)⟩
noncomputable def c3750M : Machine 4 := unpackMachine4 100789557
noncomputable def c3750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cfc3ff3ffc0fc3c3c00c3c3003c0cfc
noncomputable def c3750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333f83fe3ff83c233f43fd3ff4c3e
noncomputable def c3750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3750tl c3750tr
noncomputable def c3750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3750t⟩
theorem c3750tl_closed : every (GhostNGram.checkLocal c3750M c3750S 1) c3750tl.values = true := by
  decide +kernel
theorem c3750tr_closed : every (GhostNGram.checkLocal c3750M c3750S 1) c3750tr.values = true := by
  decide +kernel
theorem c3750t_closed : every (GhostNGram.checkLocal c3750M c3750S 1) c3750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3750tl c3750tr (by decide +kernel) c3750tl_closed c3750tr_closed
noncomputable def c3750 : VerifiedNonhalting4 := ⟨c3750M,
  GhostNGram.check_neverHalts c3750M c3750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3750t_closed)⟩
noncomputable def c3751M : Machine 4 := unpackMachine4 164789557
noncomputable def c3751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c3751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c3fe3ff8c3e0ff4ffd0f08cfe
noncomputable def c3751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3751tl c3751tr
noncomputable def c3751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3751t⟩
theorem c3751tl_closed : every (GhostNGram.checkLocal c3751M c3751S 1) c3751tl.values = true := by
  decide +kernel
theorem c3751tr_closed : every (GhostNGram.checkLocal c3751M c3751S 1) c3751tr.values = true := by
  decide +kernel
theorem c3751t_closed : every (GhostNGram.checkLocal c3751M c3751S 1) c3751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3751tl c3751tr (by decide +kernel) c3751tl_closed c3751tr_closed
noncomputable def c3751 : VerifiedNonhalting4 := ⟨c3751M,
  GhostNGram.check_neverHalts c3751M c3751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3751t_closed)⟩
noncomputable def c3752M : Machine 4 := unpackMachine4 228789557
noncomputable def c3752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff830303083c230f80f133f4cfc00c3c303ff03fd
noncomputable def c3752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3752t⟩
theorem c3752t_closed : every (GhostNGram.checkLocal c3752M c3752S 1) c3752t.values = true := by
  decide +kernel
noncomputable def c3752 : VerifiedNonhalting4 := ⟨c3752M,
  GhostNGram.check_neverHalts c3752M c3752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3752t_closed)⟩
noncomputable def c3753M : Machine 4 := unpackMachine4 420789557
noncomputable def c3753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cf3e0ff83c20ff4ffd30f80f133f0ffcf3c0030f0c3f30ffc0cfd
noncomputable def c3753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3753t⟩
theorem c3753t_closed : every (GhostNGram.checkLocal c3753M c3753S 1) c3753t.values = true := by
  decide +kernel
noncomputable def c3753 : VerifiedNonhalting4 := ⟨c3753M,
  GhostNGram.check_neverHalts c3753M c3753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3753t_closed)⟩
noncomputable def c3754M : Machine 4 := unpackMachine4 548789557
noncomputable def c3754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd33f0ffc03c7cf000c3c30fcc3ff0
noncomputable def c3754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c3fe000cc3e3ff40020f08f3e
noncomputable def c3754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3754tl c3754tr
noncomputable def c3754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3754t⟩
theorem c3754tl_closed : every (GhostNGram.checkLocal c3754M c3754S 1) c3754tl.values = true := by
  decide +kernel
theorem c3754tr_closed : every (GhostNGram.checkLocal c3754M c3754S 1) c3754tr.values = true := by
  decide +kernel
theorem c3754t_closed : every (GhostNGram.checkLocal c3754M c3754S 1) c3754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3754tl c3754tr (by decide +kernel) c3754tl_closed c3754tr_closed
noncomputable def c3754 : VerifiedNonhalting4 := ⟨c3754M,
  GhostNGram.check_neverHalts c3754M c3754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3754t_closed)⟩
noncomputable def c3755M : Machine 4 := unpackMachine4 612789557
noncomputable def c3755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4cfc3ff3cf000c3c30fcc3ff0
noncomputable def c3755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c3fe000cc3e0ff4ffd0f08f3e
noncomputable def c3755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3755tl c3755tr
noncomputable def c3755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3755t⟩
theorem c3755tl_closed : every (GhostNGram.checkLocal c3755M c3755S 1) c3755tl.values = true := by
  decide +kernel
theorem c3755tr_closed : every (GhostNGram.checkLocal c3755M c3755S 1) c3755tr.values = true := by
  decide +kernel
theorem c3755t_closed : every (GhostNGram.checkLocal c3755M c3755S 1) c3755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3755tl c3755tr (by decide +kernel) c3755tl_closed c3755tr_closed
noncomputable def c3755 : VerifiedNonhalting4 := ⟨c3755M,
  GhostNGram.check_neverHalts c3755M c3755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3755t_closed)⟩
noncomputable def c3756M : Machine 4 := unpackMachine4 740789557
noncomputable def c3756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0ccc3c233f43fd30f8cfc3ff0cf000c3c303fc00f1
noncomputable def c3756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3756t⟩
theorem c3756t_closed : every (GhostNGram.checkLocal c3756M c3756S 1) c3756t.values = true := by
  decide +kernel
noncomputable def c3756 : VerifiedNonhalting4 := ⟨c3756M,
  GhostNGram.check_neverHalts c3756M c3756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3756t_closed)⟩
noncomputable def c3757M : Machine 4 := unpackMachine4 804789557
noncomputable def c3757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff133f7ffc03c4cf133f3cfc00c3c30f0f0ffc
noncomputable def c3757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0ccfcfe0ff8ffe0f08c3e0ff4ffdfff7c3e
noncomputable def c3757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3757tl c3757tr
noncomputable def c3757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3757t⟩
theorem c3757tl_closed : every (GhostNGram.checkLocal c3757M c3757S 1) c3757tl.values = true := by
  decide +kernel
theorem c3757tr_closed : every (GhostNGram.checkLocal c3757M c3757S 1) c3757tr.values = true := by
  decide +kernel
theorem c3757t_closed : every (GhostNGram.checkLocal c3757M c3757S 1) c3757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3757tl c3757tr (by decide +kernel) c3757tl_closed c3757tr_closed
noncomputable def c3757 : VerifiedNonhalting4 := ⟨c3757M,
  GhostNGram.check_neverHalts c3757M c3757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3757t_closed)⟩
noncomputable def c3758M : Machine 4 := unpackMachine4 1060789557
noncomputable def c3758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffcfcf0cfcf3f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c3758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0cccf3e33f83fe3ff43c20fc4cfd0ff4c3e
noncomputable def c3758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3758tl c3758tr
noncomputable def c3758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3758t⟩
theorem c3758tl_closed : every (GhostNGram.checkLocal c3758M c3758S 1) c3758tl.values = true := by
  decide +kernel
theorem c3758tr_closed : every (GhostNGram.checkLocal c3758M c3758S 1) c3758tr.values = true := by
  decide +kernel
theorem c3758t_closed : every (GhostNGram.checkLocal c3758M c3758S 1) c3758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3758tl c3758tr (by decide +kernel) c3758tl_closed c3758tr_closed
noncomputable def c3758 : VerifiedNonhalting4 := ⟨c3758M,
  GhostNGram.check_neverHalts c3758M c3758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3758t_closed)⟩
noncomputable def c3759M : Machine 4 := unpackMachine4 1124789557
noncomputable def c3759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccf3e0ff83c20ff4ffd30f80f133f0ffcf3c0030f0c3f30ffc0cfd
noncomputable def c3759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3759t⟩
theorem c3759t_closed : every (GhostNGram.checkLocal c3759M c3759S 1) c3759t.values = true := by
  decide +kernel
noncomputable def c3759 : VerifiedNonhalting4 := ⟨c3759M,
  GhostNGram.check_neverHalts c3759M c3759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3759t_closed)⟩
noncomputable def c3760M : Machine 4 := unpackMachine4 1188789557
noncomputable def c3760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4cfc3ff3cf000c3c30fcc3ff0
noncomputable def c3760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccf3e0ff83c20ff4ffd0308c3e
noncomputable def c3760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3760tl c3760tr
noncomputable def c3760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3760t⟩
theorem c3760tl_closed : every (GhostNGram.checkLocal c3760M c3760S 1) c3760tl.values = true := by
  decide +kernel
theorem c3760tr_closed : every (GhostNGram.checkLocal c3760M c3760S 1) c3760tr.values = true := by
  decide +kernel
theorem c3760t_closed : every (GhostNGram.checkLocal c3760M c3760S 1) c3760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3760tl c3760tr (by decide +kernel) c3760tl_closed c3760tr_closed
noncomputable def c3760 : VerifiedNonhalting4 := ⟨c3760M,
  GhostNGram.check_neverHalts c3760M c3760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3760t_closed)⟩
noncomputable def c3761M : Machine 4 := unpackMachine4 1252789557
noncomputable def c3761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd33f0ffc03c7cf000c3c30fcc3ff0
noncomputable def c3761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303ccf3e3ff43c230f83fe
noncomputable def c3761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3761tl c3761tr
noncomputable def c3761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3761t⟩
theorem c3761tl_closed : every (GhostNGram.checkLocal c3761M c3761S 1) c3761tl.values = true := by
  decide +kernel
theorem c3761tr_closed : every (GhostNGram.checkLocal c3761M c3761S 1) c3761tr.values = true := by
  decide +kernel
theorem c3761t_closed : every (GhostNGram.checkLocal c3761M c3761S 1) c3761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3761tl c3761tr (by decide +kernel) c3761tl_closed c3761tr_closed
noncomputable def c3761 : VerifiedNonhalting4 := ⟨c3761M,
  GhostNGram.check_neverHalts c3761M c3761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3761t_closed)⟩
noncomputable def c3762M : Machine 4 := unpackMachine4 3877589557
noncomputable def c3762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff7cfd0ff70fdc3c40fd33f7ffcf3f0ffc30f003030c3c3033f00f1
noncomputable def c3762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fffecff8ffe333f0fec0f8c3e3fcbffd0fcb3f2ffc83fe
noncomputable def c3762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3762tl c3762tr
noncomputable def c3762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3762t⟩
theorem c3762tl_closed : every (GhostNGram.checkLocal c3762M c3762S 1) c3762tl.values = true := by
  decide +kernel
theorem c3762tr_closed : every (GhostNGram.checkLocal c3762M c3762S 1) c3762tr.values = true := by
  decide +kernel
theorem c3762t_closed : every (GhostNGram.checkLocal c3762M c3762S 1) c3762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3762tl c3762tr (by decide +kernel) c3762tl_closed c3762tr_closed
noncomputable def c3762 : VerifiedNonhalting4 := ⟨c3762M,
  GhostNGram.check_neverHalts c3762M c3762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3762t_closed)⟩
noncomputable def c3763M : Machine 4 := unpackMachine4 15397589557
noncomputable def c3763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ffc03c7c3d33f3cfc00c3c30f0f0ffc
noncomputable def c3763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3fe3ff8cff0fc8c3e0ff4ffdfff4cfe
noncomputable def c3763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3763tl c3763tr
noncomputable def c3763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3763t⟩
theorem c3763tl_closed : every (GhostNGram.checkLocal c3763M c3763S 1) c3763tl.values = true := by
  decide +kernel
theorem c3763tr_closed : every (GhostNGram.checkLocal c3763M c3763S 1) c3763tr.values = true := by
  decide +kernel
theorem c3763t_closed : every (GhostNGram.checkLocal c3763M c3763S 1) c3763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3763tl c3763tr (by decide +kernel) c3763tl_closed c3763tr_closed
noncomputable def c3763 : VerifiedNonhalting4 := ⟨c3763M,
  GhostNGram.check_neverHalts c3763M c3763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3763t_closed)⟩
noncomputable def c3764M : Machine 4 := unpackMachine4 16677589557
noncomputable def c3764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff7ffc03c4cfd33f3cfc00c3c30f0f0ffc
noncomputable def c3764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcffefff8cfff0fbcfefff43f230f83fe
noncomputable def c3764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3764tl c3764tr
noncomputable def c3764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3764t⟩
theorem c3764tl_closed : every (GhostNGram.checkLocal c3764M c3764S 1) c3764tl.values = true := by
  decide +kernel
theorem c3764tr_closed : every (GhostNGram.checkLocal c3764M c3764S 1) c3764tr.values = true := by
  decide +kernel
theorem c3764t_closed : every (GhostNGram.checkLocal c3764M c3764S 1) c3764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3764tl c3764tr (by decide +kernel) c3764tl_closed c3764tr_closed
noncomputable def c3764 : VerifiedNonhalting4 := ⟨c3764M,
  GhostNGram.check_neverHalts c3764M c3764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3764t_closed)⟩
noncomputable def c3765M : Machine 4 := unpackMachine4 102389557
noncomputable def c3765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffc03f0cfc00c3c30f0f3cfc
noncomputable def c3765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333f83fe3ff83f233f43fd3ff4c3e
noncomputable def c3765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3765tl c3765tr
noncomputable def c3765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3765t⟩
theorem c3765tl_closed : every (GhostNGram.checkLocal c3765M c3765S 1) c3765tl.values = true := by
  decide +kernel
theorem c3765tr_closed : every (GhostNGram.checkLocal c3765M c3765S 1) c3765tr.values = true := by
  decide +kernel
theorem c3765t_closed : every (GhostNGram.checkLocal c3765M c3765S 1) c3765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3765tl c3765tr (by decide +kernel) c3765tl_closed c3765tr_closed
noncomputable def c3765 : VerifiedNonhalting4 := ⟨c3765M,
  GhostNGram.check_neverHalts c3765M c3765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3765t_closed)⟩
noncomputable def c3766M : Machine 4 := unpackMachine4 166389557
noncomputable def c3766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83c30ff43f230f80f103f4cfc00c3c303ff0cfd
noncomputable def c3766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3766t⟩
theorem c3766t_closed : every (GhostNGram.checkLocal c3766M c3766S 1) c3766t.values = true := by
  decide +kernel
noncomputable def c3766 : VerifiedNonhalting4 := ⟨c3766M,
  GhostNGram.check_neverHalts c3766M c3766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3766t_closed)⟩
noncomputable def c3767M : Machine 4 := unpackMachine4 230389557
noncomputable def c3767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83c330f83fd0fc80fe03f4ffc03c4c3c00c3c3033f0cfd
noncomputable def c3767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3767t⟩
theorem c3767t_closed : every (GhostNGram.checkLocal c3767M c3767S 1) c3767t.values = true := by
  decide +kernel
noncomputable def c3767 : VerifiedNonhalting4 := ⟨c3767M,
  GhostNGram.check_neverHalts c3767M c3767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3767t_closed)⟩
noncomputable def c3768M : Machine 4 := unpackMachine4 422389557
noncomputable def c3768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3ff033f3f3000c3c300cc3cf0
noncomputable def c3768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf3e0ff83f233f43fd3ff4c3e
noncomputable def c3768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3768tl c3768tr
noncomputable def c3768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3768t⟩
theorem c3768tl_closed : every (GhostNGram.checkLocal c3768M c3768S 1) c3768tl.values = true := by
  decide +kernel
theorem c3768tr_closed : every (GhostNGram.checkLocal c3768M c3768S 1) c3768tr.values = true := by
  decide +kernel
theorem c3768t_closed : every (GhostNGram.checkLocal c3768M c3768S 1) c3768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3768tl c3768tr (by decide +kernel) c3768tl_closed c3768tr_closed
noncomputable def c3768 : VerifiedNonhalting4 := ⟨c3768M,
  GhostNGram.check_neverHalts c3768M c3768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3768t_closed)⟩
noncomputable def c3769M : Machine 4 := unpackMachine4 550389557
noncomputable def c3769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd33f0ffc03c7cf000c3c30fcc3ff0
noncomputable def c3769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fe030cc3e3ff43320fc8f3e
noncomputable def c3769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3769tl c3769tr
noncomputable def c3769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3769t⟩
theorem c3769tl_closed : every (GhostNGram.checkLocal c3769M c3769S 1) c3769tl.values = true := by
  decide +kernel
theorem c3769tr_closed : every (GhostNGram.checkLocal c3769M c3769S 1) c3769tr.values = true := by
  decide +kernel
theorem c3769t_closed : every (GhostNGram.checkLocal c3769M c3769S 1) c3769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3769tl c3769tr (by decide +kernel) c3769tl_closed c3769tr_closed
noncomputable def c3769 : VerifiedNonhalting4 := ⟨c3769M,
  GhostNGram.check_neverHalts c3769M c3769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3769t_closed)⟩
noncomputable def c3770M : Machine 4 := unpackMachine4 614389557
noncomputable def c3770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd33f0ffc03c7cf000c3c30fcc3ff0
noncomputable def c3770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0030c0cf3e3ff43f230f83fe
noncomputable def c3770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3770tl c3770tr
noncomputable def c3770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3770t⟩
theorem c3770tl_closed : every (GhostNGram.checkLocal c3770M c3770S 1) c3770tl.values = true := by
  decide +kernel
theorem c3770tr_closed : every (GhostNGram.checkLocal c3770M c3770S 1) c3770tr.values = true := by
  decide +kernel
theorem c3770t_closed : every (GhostNGram.checkLocal c3770M c3770S 1) c3770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3770tl c3770tr (by decide +kernel) c3770tl_closed c3770tr_closed
noncomputable def c3770 : VerifiedNonhalting4 := ⟨c3770M,
  GhostNGram.check_neverHalts c3770M c3770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3770t_closed)⟩
noncomputable def c3771M : Machine 4 := unpackMachine4 742389557
noncomputable def c3771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe0fcc3fd0fc8c3e3ff00f100c3c3033f0cfd
noncomputable def c3771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3771t⟩
theorem c3771t_closed : every (GhostNGram.checkLocal c3771M c3771S 1) c3771t.values = true := by
  decide +kernel
noncomputable def c3771 : VerifiedNonhalting4 := ⟨c3771M,
  GhostNGram.check_neverHalts c3771M c3771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3771t_closed)⟩
noncomputable def c3772M : Machine 4 := unpackMachine4 806389557
noncomputable def c3772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83f33ff43f230f80f133f4cfc00c3c303ff03fd
noncomputable def c3772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3772t⟩
theorem c3772t_closed : every (GhostNGram.checkLocal c3772M c3772S 1) c3772t.values = true := by
  decide +kernel
noncomputable def c3772 : VerifiedNonhalting4 := ⟨c3772M,
  GhostNGram.check_neverHalts c3772M c3772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3772t_closed)⟩
noncomputable def c3773M : Machine 4 := unpackMachine4 870389557
noncomputable def c3773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff0cfc00c3c30f0f3cfc
noncomputable def c3773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe3ff8c3e0ff4ffd0fc8cfe
noncomputable def c3773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3773tl c3773tr
noncomputable def c3773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3773t⟩
theorem c3773tl_closed : every (GhostNGram.checkLocal c3773M c3773S 1) c3773tl.values = true := by
  decide +kernel
theorem c3773tr_closed : every (GhostNGram.checkLocal c3773M c3773S 1) c3773tr.values = true := by
  decide +kernel
theorem c3773t_closed : every (GhostNGram.checkLocal c3773M c3773S 1) c3773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3773tl c3773tr (by decide +kernel) c3773tl_closed c3773tr_closed
noncomputable def c3773 : VerifiedNonhalting4 := ⟨c3773M,
  GhostNGram.check_neverHalts c3773M c3773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3773t_closed)⟩
noncomputable def c3774M : Machine 4 := unpackMachine4 1062389557
noncomputable def c3774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3f0ffcfff3c3c00c3c300fc0cfc
noncomputable def c3774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333f83fe3ff83f233f43fd3ff4c3e
noncomputable def c3774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3774tl c3774tr
noncomputable def c3774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3774t⟩
theorem c3774tl_closed : every (GhostNGram.checkLocal c3774M c3774S 1) c3774tl.values = true := by
  decide +kernel
theorem c3774tr_closed : every (GhostNGram.checkLocal c3774M c3774S 1) c3774tr.values = true := by
  decide +kernel
theorem c3774t_closed : every (GhostNGram.checkLocal c3774M c3774S 1) c3774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3774tl c3774tr (by decide +kernel) c3774tl_closed c3774tr_closed
noncomputable def c3774 : VerifiedNonhalting4 := ⟨c3774M,
  GhostNGram.check_neverHalts c3774M c3774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3774t_closed)⟩
noncomputable def c3775M : Machine 4 := unpackMachine4 1126389557
noncomputable def c3775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c3775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe3ff8c3e0ff4ffd0fc8cfe
noncomputable def c3775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3775tl c3775tr
noncomputable def c3775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3775t⟩
theorem c3775tl_closed : every (GhostNGram.checkLocal c3775M c3775S 1) c3775tl.values = true := by
  decide +kernel
theorem c3775tr_closed : every (GhostNGram.checkLocal c3775M c3775S 1) c3775tr.values = true := by
  decide +kernel
theorem c3775t_closed : every (GhostNGram.checkLocal c3775M c3775S 1) c3775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3775tl c3775tr (by decide +kernel) c3775tl_closed c3775tr_closed
noncomputable def c3775 : VerifiedNonhalting4 := ⟨c3775M,
  GhostNGram.check_neverHalts c3775M c3775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3775t_closed)⟩
noncomputable def c3776M : Machine 4 := unpackMachine4 1190389557
noncomputable def c3776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe0fcc3fd0fc8c3e3ff00f100c3c3033f0cfd
noncomputable def c3776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3776t⟩
theorem c3776t_closed : every (GhostNGram.checkLocal c3776M c3776S 1) c3776t.values = true := by
  decide +kernel
noncomputable def c3776 : VerifiedNonhalting4 := ⟨c3776M,
  GhostNGram.check_neverHalts c3776M c3776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3776t_closed)⟩
noncomputable def c3777M : Machine 4 := unpackMachine4 1254389557
noncomputable def c3777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe0fcc3fd0fc8c3e3ff00f100c3c3033f0cfd
noncomputable def c3777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3777t⟩
theorem c3777t_closed : every (GhostNGram.checkLocal c3777M c3777S 1) c3777t.values = true := by
  decide +kernel
noncomputable def c3777 : VerifiedNonhalting4 := ⟨c3777M,
  GhostNGram.check_neverHalts c3777M c3777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3777t_closed)⟩
noncomputable def c3778M : Machine 4 := unpackMachine4 35349577
noncomputable def c3778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3fe33f4c3e33f0030f0c00f1
noncomputable def c3778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3778t⟩
theorem c3778t_closed : every (GhostNGram.checkLocal c3778M c3778S 1) c3778t.values = true := by
  decide +kernel
noncomputable def c3778 : VerifiedNonhalting4 := ⟨c3778M,
  GhostNGram.check_neverHalts c3778M c3778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3778t_closed)⟩
noncomputable def c3779M : Machine 4 := unpackMachine4 1379349597
noncomputable def c3779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc3e0ff83c333f00f100c3c3003f0cfd
noncomputable def c3779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3779t⟩
theorem c3779t_closed : every (GhostNGram.checkLocal c3779M c3779S 1) c3779t.values = true := by
  decide +kernel
noncomputable def c3779 : VerifiedNonhalting4 := ⟨c3779M,
  GhostNGram.check_neverHalts c3779M c3779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3779t_closed)⟩
noncomputable def c3780M : Machine 4 := unpackMachine4 1571349597
noncomputable def c3780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f0c3fe030c00f33f4cfc03c403c00c3c3003f0c3e
noncomputable def c3780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3780t⟩
theorem c3780t_closed : every (GhostNGram.checkLocal c3780M c3780S 1) c3780t.values = true := by
  decide +kernel
noncomputable def c3780 : VerifiedNonhalting4 := ⟨c3780M,
  GhostNGram.check_neverHalts c3780M c3780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3780t_closed)⟩
noncomputable def c3781M : Machine 4 := unpackMachine4 1699349597
noncomputable def c3781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffc00fc33f3f3000c3c300cc3cf0
noncomputable def c3781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3fe0f0cc3e03c4cfd3ff4f3e
noncomputable def c3781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3781tl c3781tr
noncomputable def c3781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3781t⟩
theorem c3781tl_closed : every (GhostNGram.checkLocal c3781M c3781S 1) c3781tl.values = true := by
  decide +kernel
theorem c3781tr_closed : every (GhostNGram.checkLocal c3781M c3781S 1) c3781tr.values = true := by
  decide +kernel
theorem c3781t_closed : every (GhostNGram.checkLocal c3781M c3781S 1) c3781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3781tl c3781tr (by decide +kernel) c3781tl_closed c3781tr_closed
noncomputable def c3781 : VerifiedNonhalting4 := ⟨c3781M,
  GhostNGram.check_neverHalts c3781M c3781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3781t_closed)⟩
noncomputable def c3782M : Machine 4 := unpackMachine4 1891349597
noncomputable def c3782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc03f0cfc0ff3cf000c3c30fcc3ff0
noncomputable def c3782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf000c3030f0cf3e33f4ffd30f83fe
noncomputable def c3782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3782tl c3782tr
noncomputable def c3782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3782t⟩
theorem c3782tl_closed : every (GhostNGram.checkLocal c3782M c3782S 1) c3782tl.values = true := by
  decide +kernel
theorem c3782tr_closed : every (GhostNGram.checkLocal c3782M c3782S 1) c3782tr.values = true := by
  decide +kernel
theorem c3782t_closed : every (GhostNGram.checkLocal c3782M c3782S 1) c3782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3782tl c3782tr (by decide +kernel) c3782tl_closed c3782tr_closed
noncomputable def c3782 : VerifiedNonhalting4 := ⟨c3782M,
  GhostNGram.check_neverHalts c3782M c3782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3782t_closed)⟩
noncomputable def c3783M : Machine 4 := unpackMachine4 2019349597
noncomputable def c3783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc3e0ff83f333f00f100c3c3003f0cfd
noncomputable def c3783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3783t⟩
theorem c3783t_closed : every (GhostNGram.checkLocal c3783M c3783S 1) c3783t.values = true := by
  decide +kernel
noncomputable def c3783 : VerifiedNonhalting4 := ⟨c3783M,
  GhostNGram.check_neverHalts c3783M c3783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3783t_closed)⟩
noncomputable def c3784M : Machine 4 := unpackMachine4 2083349597
noncomputable def c3784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc3e0ff83f333f00f100c3c3003f0cfd
noncomputable def c3784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3784t⟩
theorem c3784t_closed : every (GhostNGram.checkLocal c3784M c3784S 1) c3784t.values = true := by
  decide +kernel
noncomputable def c3784 : VerifiedNonhalting4 := ⟨c3784M,
  GhostNGram.check_neverHalts c3784M c3784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3784t_closed)⟩
noncomputable def c3785M : Machine 4 := unpackMachine4 2147349597
noncomputable def c3785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f8cfef3f40f133f4c3e33f00fcc3f303c00c3c30f0f3cfc
noncomputable def c3785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccfffccccf0f3fcf30fcfffe0ff8ffe33ccff3
noncomputable def c3785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3785tl c3785tr
noncomputable def c3785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3785t⟩
theorem c3785tl_closed : every (GhostNGram.checkLocal c3785M c3785S 1) c3785tl.values = true := by
  decide +kernel
theorem c3785tr_closed : every (GhostNGram.checkLocal c3785M c3785S 1) c3785tr.values = true := by
  decide +kernel
theorem c3785t_closed : every (GhostNGram.checkLocal c3785M c3785S 1) c3785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3785tl c3785tr (by decide +kernel) c3785tl_closed c3785tr_closed
noncomputable def c3785 : VerifiedNonhalting4 := ⟨c3785M,
  GhostNGram.check_neverHalts c3785M c3785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3785t_closed)⟩
noncomputable def c3786M : Machine 4 := unpackMachine4 2211349597
noncomputable def c3786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f4c3ef3c40f133c4cfd33f00fcc3f3c3000c3030c0f3cfc
noncomputable def c3786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33fc0f333c3cf3fcfcf30fcfffe0ff8ffe33cfff3
noncomputable def c3786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3786tl c3786tr
noncomputable def c3786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3786t⟩
theorem c3786tl_closed : every (GhostNGram.checkLocal c3786M c3786S 1) c3786tl.values = true := by
  decide +kernel
theorem c3786tr_closed : every (GhostNGram.checkLocal c3786M c3786S 1) c3786tr.values = true := by
  decide +kernel
theorem c3786t_closed : every (GhostNGram.checkLocal c3786M c3786S 1) c3786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3786tl c3786tr (by decide +kernel) c3786tl_closed c3786tr_closed
noncomputable def c3786 : VerifiedNonhalting4 := ⟨c3786M,
  GhostNGram.check_neverHalts c3786M c3786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3786t_closed)⟩
noncomputable def c3787M : Machine 4 := unpackMachine4 2339349597
noncomputable def c3787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff03fc33f3cfccff3c3c03f03f000c3c30c0f30fc
noncomputable def c3787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf0fccff3333c3fe3ff8c3e0fc4cfd33f8cf3
noncomputable def c3787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3787tl c3787tr
noncomputable def c3787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3787t⟩
theorem c3787tl_closed : every (GhostNGram.checkLocal c3787M c3787S 1) c3787tl.values = true := by
  decide +kernel
theorem c3787tr_closed : every (GhostNGram.checkLocal c3787M c3787S 1) c3787tr.values = true := by
  decide +kernel
theorem c3787t_closed : every (GhostNGram.checkLocal c3787M c3787S 1) c3787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3787tl c3787tr (by decide +kernel) c3787tl_closed c3787tr_closed
noncomputable def c3787 : VerifiedNonhalting4 := ⟨c3787M,
  GhostNGram.check_neverHalts c3787M c3787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3787t_closed)⟩
noncomputable def c3788M : Machine 4 := unpackMachine4 2531349597
noncomputable def c3788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3cf33f4c3e0ff83fc3ff00fc00c3c3033f00f1
noncomputable def c3788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3788t⟩
theorem c3788t_closed : every (GhostNGram.checkLocal c3788M c3788S 1) c3788t.values = true := by
  decide +kernel
noncomputable def c3788 : VerifiedNonhalting4 := ⟨c3788M,
  GhostNGram.check_neverHalts c3788M c3788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3788t_closed)⟩
noncomputable def c3789M : Machine 4 := unpackMachine4 2596309597
noncomputable def c3789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ffc0cfc3ff3f3000c3c300cc3cf0
noncomputable def c3789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf3e0ff83c233f43fd3ff4c3e
noncomputable def c3789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3789tl c3789tr
noncomputable def c3789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3789t⟩
theorem c3789tl_closed : every (GhostNGram.checkLocal c3789M c3789S 1) c3789tl.values = true := by
  decide +kernel
theorem c3789tr_closed : every (GhostNGram.checkLocal c3789M c3789S 1) c3789tr.values = true := by
  decide +kernel
theorem c3789t_closed : every (GhostNGram.checkLocal c3789M c3789S 1) c3789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3789tl c3789tr (by decide +kernel) c3789tl_closed c3789tr_closed
noncomputable def c3789 : VerifiedNonhalting4 := ⟨c3789M,
  GhostNGram.check_neverHalts c3789M c3789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3789t_closed)⟩
noncomputable def c3790M : Machine 4 := unpackMachine4 3875989597
noncomputable def c3790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0ff80cf30f83c200f80fe03f4cfc03c7c3000c0c3030f0cfd
noncomputable def c3790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3790t⟩
theorem c3790t_closed : every (GhostNGram.checkLocal c3790M c3790S 1) c3790t.values = true := by
  decide +kernel
noncomputable def c3790 : VerifiedNonhalting4 := ⟨c3790M,
  GhostNGram.check_neverHalts c3790M c3790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3790t_closed)⟩
noncomputable def c3791M : Machine 4 := unpackMachine4 3876309597
noncomputable def c3791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0ffc30f0ff0ffc0f3c33c0f30fcc3c3000c0c300cc3cf0
noncomputable def c3791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c0fe0cf8f3e0ff83c200f83fd03f4cfd3ff4c3e
noncomputable def c3791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3791tl c3791tr
noncomputable def c3791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3791t⟩
theorem c3791tl_closed : every (GhostNGram.checkLocal c3791M c3791S 1) c3791tl.values = true := by
  decide +kernel
theorem c3791tr_closed : every (GhostNGram.checkLocal c3791M c3791S 1) c3791tr.values = true := by
  decide +kernel
theorem c3791t_closed : every (GhostNGram.checkLocal c3791M c3791S 1) c3791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3791tl c3791tr (by decide +kernel) c3791tl_closed c3791tr_closed
noncomputable def c3791 : VerifiedNonhalting4 := ⟨c3791M,
  GhostNGram.check_neverHalts c3791M c3791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3791t_closed)⟩
noncomputable def c3792M : Machine 4 := unpackMachine4 3877589597
noncomputable def c3792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcb3f23fcbcfdc3f4cfd0fcb0f1f3f00f130f003030c3c3033f00fd
noncomputable def c3792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3fffecff8ffec3fb03e30f80fe0ff80cf
noncomputable def c3792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c3792tl c3792tr
noncomputable def c3792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3792t⟩
theorem c3792tl_closed : every (GhostNGram.checkLocal c3792M c3792S 1) c3792tl.values = true := by
  decide +kernel
theorem c3792tr_closed : every (GhostNGram.checkLocal c3792M c3792S 1) c3792tr.values = true := by
  decide +kernel
theorem c3792t_closed : every (GhostNGram.checkLocal c3792M c3792S 1) c3792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c3792tl c3792tr (by decide +kernel) c3792tl_closed c3792tr_closed
noncomputable def c3792 : VerifiedNonhalting4 := ⟨c3792M,
  GhostNGram.check_neverHalts c3792M c3792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3792t_closed)⟩
noncomputable def c3793M : Machine 4 := unpackMachine4 3877909597
noncomputable def c3793tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xce73400e7bbd00173400e7bbd02e73400e7bbd00000000e7bbd0ce68b000037cc0000d000037cc000b400e7bbd00168b000037cc2d28b0000038ccd28b0000038ca528b000001800000000000180000a9000001800528b000001800028b0000038c2e68b000037cc
noncomputable def c3793tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x73696ce7391cf77cd1000050000048e017391cf77cd1000051cf77cd1000b91cf77cd12e7391cf77cd12d294000039ad00005000039a500294000039ad000000000328101729000738ec2e729000738ecce729000738ec000001cf77281cd294000039ad
noncomputable def c3793tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 725849946348) c3793tll c3793tlr
noncomputable def c3793trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xb900e7b4dece69400073dd20000500e7b4de0169400073dd2ce734000735c60001400073dd22e69400073dd201734000735c6ce694000035be000b4000735c601694000035be2d2940000059ecd2940000059e00014000035be2e694000035be2e734000735c6
noncomputable def c3793trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x6fa372e7340006fa2fce7340006fa2f000b40006fa2f2e69400007a2fce69400007a2f017340006fa2f0001400007a2f2e73900e71a27ce73900e71a27000b900e71a272e73900e7b4dece73900e7b4de0000500e71a270173900e71a270169400007a2f
noncomputable def c3793tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25533595759838) c3793trl c3793trr
noncomputable def c3793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2834678416798) c3793tl c3793tr
noncomputable def c3793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 4 5 0xe7b000730000300000), (unpackWindows 17 4 5 0xce7392e73901739000b9ce7342e73401734ce6942e694cd2942d2940169400294000b4000140000500000), c3793t⟩
theorem c3793tll_closed : every (GhostNGram.checkLocal c3793M c3793S 3) c3793tll.values = true := by
  decide +kernel
theorem c3793tlr_closed : every (GhostNGram.checkLocal c3793M c3793S 3) c3793tlr.values = true := by
  decide +kernel
theorem c3793tl_closed : every (GhostNGram.checkLocal c3793M c3793S 3) c3793tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 725849946348) c3793tll c3793tlr (by decide +kernel) c3793tll_closed c3793tlr_closed
theorem c3793trl_closed : every (GhostNGram.checkLocal c3793M c3793S 3) c3793trl.values = true := by
  decide +kernel
theorem c3793trr_closed : every (GhostNGram.checkLocal c3793M c3793S 3) c3793trr.values = true := by
  decide +kernel
theorem c3793tr_closed : every (GhostNGram.checkLocal c3793M c3793S 3) c3793tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25533595759838) c3793trl c3793trr (by decide +kernel) c3793trl_closed c3793trr_closed
theorem c3793t_closed : every (GhostNGram.checkLocal c3793M c3793S 3) c3793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2834678416798) c3793tl c3793tr (by decide +kernel) c3793tl_closed c3793tr_closed
noncomputable def c3793 : VerifiedNonhalting4 := ⟨c3793M,
  GhostNGram.check_neverHalts c3793M c3793S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3793t_closed)⟩
noncomputable def c3794M : Machine 4 := unpackMachine4 5219349597
noncomputable def c3794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c3fe000c00f03c4cfd00c3c3033f0c3e
noncomputable def c3794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3794t⟩
theorem c3794t_closed : every (GhostNGram.checkLocal c3794M c3794S 1) c3794t.values = true := by
  decide +kernel
noncomputable def c3794 : VerifiedNonhalting4 := ⟨c3794M,
  GhostNGram.check_neverHalts c3794M c3794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3794t_closed)⟩
noncomputable def c3795M : Machine 4 := unpackMachine4 5411349597
noncomputable def c3795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c3fe000c00f03c4cfd00c3c3033f0c3e
noncomputable def c3795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3795t⟩
theorem c3795t_closed : every (GhostNGram.checkLocal c3795M c3795S 1) c3795t.values = true := by
  decide +kernel
noncomputable def c3795 : VerifiedNonhalting4 := ⟨c3795M,
  GhostNGram.check_neverHalts c3795M c3795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3795t_closed)⟩
noncomputable def c3796M : Machine 4 := unpackMachine4 5539349597
noncomputable def c3796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c3fe000c00f03c4cfd00c3c3033f0c3e
noncomputable def c3796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3796t⟩
theorem c3796t_closed : every (GhostNGram.checkLocal c3796M c3796S 1) c3796t.values = true := by
  decide +kernel
noncomputable def c3796 : VerifiedNonhalting4 := ⟨c3796M,
  GhostNGram.check_neverHalts c3796M c3796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3796t_closed)⟩
noncomputable def c3797M : Machine 4 := unpackMachine4 5731349597
noncomputable def c3797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c3fe000c00f03c4cfd00c3c3033f0c3e
noncomputable def c3797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3797t⟩
theorem c3797t_closed : every (GhostNGram.checkLocal c3797M c3797S 1) c3797t.values = true := by
  decide +kernel
noncomputable def c3797 : VerifiedNonhalting4 := ⟨c3797M,
  GhostNGram.check_neverHalts c3797M c3797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3797t_closed)⟩
noncomputable def c3798M : Machine 4 := unpackMachine4 6051349597
noncomputable def c3798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fecff8cfdf3f4c3ef3f00f100c3c3033f30f1
noncomputable def c3798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cff0cc00ffff803330cc0cf
noncomputable def c3798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3798tl c3798tr
noncomputable def c3798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3798t⟩
theorem c3798tl_closed : every (GhostNGram.checkLocal c3798M c3798S 1) c3798tl.values = true := by
  decide +kernel
theorem c3798tr_closed : every (GhostNGram.checkLocal c3798M c3798S 1) c3798tr.values = true := by
  decide +kernel
theorem c3798t_closed : every (GhostNGram.checkLocal c3798M c3798S 1) c3798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3798tl c3798tr (by decide +kernel) c3798tl_closed c3798tr_closed
noncomputable def c3798 : VerifiedNonhalting4 := ⟨c3798M,
  GhostNGram.check_neverHalts c3798M c3798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3798t_closed)⟩
noncomputable def c3799M : Machine 4 := unpackMachine4 6179349597
noncomputable def c3799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f8cfdf3f4ff10fc73f1ffc40f133f3cfcc3c0030f0c00f0f0f30f1
noncomputable def c3799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3f00f00cc00f3ffbcfe0ffb3fefff80cf
noncomputable def c3799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3799tl c3799tr
noncomputable def c3799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3799t⟩
theorem c3799tl_closed : every (GhostNGram.checkLocal c3799M c3799S 1) c3799tl.values = true := by
  decide +kernel
theorem c3799tr_closed : every (GhostNGram.checkLocal c3799M c3799S 1) c3799tr.values = true := by
  decide +kernel
theorem c3799t_closed : every (GhostNGram.checkLocal c3799M c3799S 1) c3799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3799tl c3799tr (by decide +kernel) c3799tl_closed c3799tr_closed
noncomputable def c3799 : VerifiedNonhalting4 := ⟨c3799M,
  GhostNGram.check_neverHalts c3799M c3799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3799t_closed)⟩
noncomputable def c3800M : Machine 4 := unpackMachine4 6243349597
noncomputable def c3800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c3fe00cc00f03c4cfd00c3c3033f0c3e
noncomputable def c3800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3800t⟩
theorem c3800t_closed : every (GhostNGram.checkLocal c3800M c3800S 1) c3800t.values = true := by
  decide +kernel
noncomputable def c3800 : VerifiedNonhalting4 := ⟨c3800M,
  GhostNGram.check_neverHalts c3800M c3800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3800t_closed)⟩
noncomputable def c3801M : Machine 4 := unpackMachine4 6371349597
noncomputable def c3801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0fcc03303cc00f30f80f133f4cfc00c3c303ff03fe
noncomputable def c3801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3801t⟩
theorem c3801t_closed : every (GhostNGram.checkLocal c3801M c3801S 1) c3801t.values = true := by
  decide +kernel
noncomputable def c3801 : VerifiedNonhalting4 := ⟨c3801M,
  GhostNGram.check_neverHalts c3801M c3801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3801t_closed)⟩
noncomputable def c3802M : Machine 4 := unpackMachine4 7715349597
noncomputable def c3802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3cf83fe3ff40f133f4c3e33f3cf0ffc033000c3c30fcc0ffc
noncomputable def c3802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3802t⟩
theorem c3802t_closed : every (GhostNGram.checkLocal c3802M c3802S 1) c3802t.values = true := by
  decide +kernel
noncomputable def c3802 : VerifiedNonhalting4 := ⟨c3802M,
  GhostNGram.check_neverHalts c3802M c3802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3802t_closed)⟩
noncomputable def c3803M : Machine 4 := unpackMachine4 8996789597
noncomputable def c3803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133f4ffc00c4331f3c3ff000c3c30fcc0cfc
noncomputable def c3803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3fe003c30f3f08c3e3008f023308f3e
noncomputable def c3803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3803tl c3803tr
noncomputable def c3803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3803t⟩
theorem c3803tl_closed : every (GhostNGram.checkLocal c3803M c3803S 1) c3803tl.values = true := by
  decide +kernel
theorem c3803tr_closed : every (GhostNGram.checkLocal c3803M c3803S 1) c3803tr.values = true := by
  decide +kernel
theorem c3803t_closed : every (GhostNGram.checkLocal c3803M c3803S 1) c3803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3803tl c3803tr (by decide +kernel) c3803tl_closed c3803tr_closed
noncomputable def c3803 : VerifiedNonhalting4 := ⟨c3803M,
  GhostNGram.check_neverHalts c3803M c3803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3803t_closed)⟩
noncomputable def c3804M : Machine 4 := unpackMachine4 8997589597
noncomputable def c3804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3d3cf433133f0ffc03c7ff030f3f3000c3c30f3c0f3c
noncomputable def c3804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfff3c0cff03ff0ff33cf3e03f8ff23ff4cf230f83fe
noncomputable def c3804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3804tl c3804tr
noncomputable def c3804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3804t⟩
theorem c3804tl_closed : every (GhostNGram.checkLocal c3804M c3804S 1) c3804tl.values = true := by
  decide +kernel
theorem c3804tr_closed : every (GhostNGram.checkLocal c3804M c3804S 1) c3804tr.values = true := by
  decide +kernel
theorem c3804t_closed : every (GhostNGram.checkLocal c3804M c3804S 1) c3804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3804tl c3804tr (by decide +kernel) c3804tl_closed c3804tr_closed
noncomputable def c3804 : VerifiedNonhalting4 := ⟨c3804M,
  GhostNGram.check_neverHalts c3804M c3804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3804t_closed)⟩
noncomputable def c3805M : Machine 4 := unpackMachine4 8998389597
noncomputable def c3805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83cf33c8ff230f833103c4cfc00c3c303ff0cfd
noncomputable def c3805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3805t⟩
theorem c3805t_closed : every (GhostNGram.checkLocal c3805M c3805S 1) c3805t.values = true := by
  decide +kernel
noncomputable def c3805 : VerifiedNonhalting4 := ⟨c3805M,
  GhostNGram.check_neverHalts c3805M c3805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3805t_closed)⟩
noncomputable def c3806M : Machine 4 := unpackMachine4 10276309597
noncomputable def c3806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3cf83fe0c08cfd3ff4c3e3ff3ff033f3f3000c3c30f3c00f1
noncomputable def c3806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3806t⟩
theorem c3806t_closed : every (GhostNGram.checkLocal c3806M c3806S 1) c3806t.values = true := by
  decide +kernel
noncomputable def c3806 : VerifiedNonhalting4 := ⟨c3806M,
  GhostNGram.check_neverHalts c3806M c3806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3806t_closed)⟩
noncomputable def c3807M : Machine 4 := unpackMachine4 10277909597
noncomputable def c3807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcf3f0ffcfcf3ff0f0f0cfc0fc0cf0f3c3f3000c3c3003c0ff0
noncomputable def c3807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cf0ff8f3e33f8ffe30f83320fc83fd0fc4cfd3ff433e
noncomputable def c3807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3807tl c3807tr
noncomputable def c3807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3807t⟩
theorem c3807tl_closed : every (GhostNGram.checkLocal c3807M c3807S 1) c3807tl.values = true := by
  decide +kernel
theorem c3807tr_closed : every (GhostNGram.checkLocal c3807M c3807S 1) c3807tr.values = true := by
  decide +kernel
theorem c3807t_closed : every (GhostNGram.checkLocal c3807M c3807S 1) c3807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3807tl c3807tr (by decide +kernel) c3807tl_closed c3807tr_closed
noncomputable def c3807 : VerifiedNonhalting4 := ⟨c3807M,
  GhostNGram.check_neverHalts c3807M c3807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3807t_closed)⟩
noncomputable def c3808M : Machine 4 := unpackMachine4 11619349597
noncomputable def c3808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff3ffc33f3c3cfcf3cfc0fc00f0f3c033000c3c30fcc3ff0
noncomputable def c3808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfcf0c3c0030c0cccf0ff8f3e33f8ffd0fc4cfd30f8ffe
noncomputable def c3808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3808tl c3808tr
noncomputable def c3808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3808t⟩
theorem c3808tl_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808tl.values = true := by
  decide +kernel
theorem c3808tr_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808tr.values = true := by
  decide +kernel
theorem c3808t_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3808tl c3808tr (by decide +kernel) c3808tl_closed c3808tr_closed
noncomputable def c3808 : VerifiedNonhalting4 := ⟨c3808M,
  GhostNGram.check_neverHalts c3808M c3808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3808t_closed)⟩
noncomputable def c3809M : Machine 4 := unpackMachine4 11811349597
noncomputable def c3809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf030c0030c0c3c330f80f133f4cfc00c3c303ff03fe
noncomputable def c3809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3809t⟩
theorem c3809t_closed : every (GhostNGram.checkLocal c3809M c3809S 1) c3809t.values = true := by
  decide +kernel
noncomputable def c3809 : VerifiedNonhalting4 := ⟨c3809M,
  GhostNGram.check_neverHalts c3809M c3809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3809t_closed)⟩
noncomputable def c3810M : Machine 4 := unpackMachine4 11939349597
noncomputable def c3810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0ff830330f8cfd3ff4f3e3ff3ff033f3f3000c3c30f3c00f1
noncomputable def c3810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3810t⟩
theorem c3810t_closed : every (GhostNGram.checkLocal c3810M c3810S 1) c3810t.values = true := by
  decide +kernel
noncomputable def c3810 : VerifiedNonhalting4 := ⟨c3810M,
  GhostNGram.check_neverHalts c3810M c3810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3810t_closed)⟩
noncomputable def c3811M : Machine 4 := unpackMachine4 12131349597
noncomputable def c3811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c0030c0cf3e3ff4c3e0ff80f133f0ffcf3c0030f0c3f30ffc0cfd
noncomputable def c3811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3811t⟩
theorem c3811t_closed : every (GhostNGram.checkLocal c3811M c3811S 1) c3811t.values = true := by
  decide +kernel
noncomputable def c3811 : VerifiedNonhalting4 := ⟨c3811M,
  GhostNGram.check_neverHalts c3811M c3811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3811t_closed)⟩
noncomputable def c3812M : Machine 4 := unpackMachine4 12451349597
noncomputable def c3812tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc33f3cfc3ff3cf000c3c30fcc3ff0
noncomputable def c3812tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffe3cf83fe3ffbffd33f7cfd3ff4c3e
noncomputable def c3812tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3812tll c3812tlr
noncomputable def c3812trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccf3330cfc330ccff33
noncomputable def c3812trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3cf0f303fc0f0c3ff0f
noncomputable def c3812tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c3812trl c3812trr
noncomputable def c3812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c3812tl c3812tr
noncomputable def c3812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3812t⟩
theorem c3812tll_closed : every (GhostNGram.checkLocal c3812M c3812S 1) c3812tll.values = true := by
  decide +kernel
theorem c3812tlr_closed : every (GhostNGram.checkLocal c3812M c3812S 1) c3812tlr.values = true := by
  decide +kernel
theorem c3812tl_closed : every (GhostNGram.checkLocal c3812M c3812S 1) c3812tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3812tll c3812tlr (by decide +kernel) c3812tll_closed c3812tlr_closed
theorem c3812trl_closed : every (GhostNGram.checkLocal c3812M c3812S 1) c3812trl.values = true := by
  decide +kernel
theorem c3812trr_closed : every (GhostNGram.checkLocal c3812M c3812S 1) c3812trr.values = true := by
  decide +kernel
theorem c3812tr_closed : every (GhostNGram.checkLocal c3812M c3812S 1) c3812tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c3812trl c3812trr (by decide +kernel) c3812trl_closed c3812trr_closed
theorem c3812t_closed : every (GhostNGram.checkLocal c3812M c3812S 1) c3812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c3812tl c3812tr (by decide +kernel) c3812tl_closed c3812tr_closed
noncomputable def c3812 : VerifiedNonhalting4 := ⟨c3812M,
  GhostNGram.check_neverHalts c3812M c3812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3812t_closed)⟩
noncomputable def c3813M : Machine 4 := unpackMachine4 12579349597
noncomputable def c3813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03c7cfcfcf0cfc3ff3cf0ffc3f3000c3c3003c3c3c
noncomputable def c3813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3c30f00cc333333ccfe0ff8c3e33f4ffd3cf8ffe
noncomputable def c3813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3813tl c3813tr
noncomputable def c3813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3813t⟩
theorem c3813tl_closed : every (GhostNGram.checkLocal c3813M c3813S 1) c3813tl.values = true := by
  decide +kernel
theorem c3813tr_closed : every (GhostNGram.checkLocal c3813M c3813S 1) c3813tr.values = true := by
  decide +kernel
theorem c3813t_closed : every (GhostNGram.checkLocal c3813M c3813S 1) c3813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3813tl c3813tr (by decide +kernel) c3813tl_closed c3813tr_closed
noncomputable def c3813 : VerifiedNonhalting4 := ⟨c3813M,
  GhostNGram.check_neverHalts c3813M c3813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3813t_closed)⟩
noncomputable def c3814M : Machine 4 := unpackMachine4 12643349597
noncomputable def c3814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0ff833330f8cfd3ff4f3e3ff3ff033f3f3000c3c30f3c00f1
noncomputable def c3814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3814t⟩
theorem c3814t_closed : every (GhostNGram.checkLocal c3814M c3814S 1) c3814t.values = true := by
  decide +kernel
noncomputable def c3814 : VerifiedNonhalting4 := ⟨c3814M,
  GhostNGram.check_neverHalts c3814M c3814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3814t_closed)⟩
noncomputable def c3815M : Machine 4 := unpackMachine4 12771349597
noncomputable def c3815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4cfc3ff3cf000c3c30fcc3ff0
noncomputable def c3815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0f30fcc3fe3ff4c3e3cf8333
noncomputable def c3815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3815tl c3815tr
noncomputable def c3815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3815t⟩
theorem c3815tl_closed : every (GhostNGram.checkLocal c3815M c3815S 1) c3815tl.values = true := by
  decide +kernel
theorem c3815tr_closed : every (GhostNGram.checkLocal c3815M c3815S 1) c3815tr.values = true := by
  decide +kernel
theorem c3815t_closed : every (GhostNGram.checkLocal c3815M c3815S 1) c3815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3815tl c3815tr (by decide +kernel) c3815tl_closed c3815tr_closed
noncomputable def c3815 : VerifiedNonhalting4 := ⟨c3815M,
  GhostNGram.check_neverHalts c3815M c3815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3815t_closed)⟩
noncomputable def c3816M : Machine 4 := unpackMachine4 14115349597
noncomputable def c3816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3e0ff80f100c3c3033f0cfd
noncomputable def c3816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3816t⟩
theorem c3816t_closed : every (GhostNGram.checkLocal c3816M c3816S 1) c3816t.values = true := by
  decide +kernel
noncomputable def c3816 : VerifiedNonhalting4 := ⟨c3816M,
  GhostNGram.check_neverHalts c3816M c3816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3816t_closed)⟩
noncomputable def c3817M : Machine 4 := unpackMachine4 15395349597
noncomputable def c3817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3e0ff80f100c3c3033f0cfd
noncomputable def c3817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3817t⟩
theorem c3817t_closed : every (GhostNGram.checkLocal c3817M c3817S 1) c3817t.values = true := by
  decide +kernel
noncomputable def c3817 : VerifiedNonhalting4 := ⟨c3817M,
  GhostNGram.check_neverHalts c3817M c3817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3817t_closed)⟩
noncomputable def c3818M : Machine 4 := unpackMachine4 16675349597
noncomputable def c3818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8cfdf3f4c3e33f3cfc00c3c30f0f00f1
noncomputable def c3818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffffef3f83fe3ff8cff
noncomputable def c3818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3818tl c3818tr
noncomputable def c3818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3818t⟩
theorem c3818tl_closed : every (GhostNGram.checkLocal c3818M c3818S 1) c3818tl.values = true := by
  decide +kernel
theorem c3818tr_closed : every (GhostNGram.checkLocal c3818M c3818S 1) c3818tr.values = true := by
  decide +kernel
theorem c3818t_closed : every (GhostNGram.checkLocal c3818M c3818S 1) c3818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3818tl c3818tr (by decide +kernel) c3818tl_closed c3818tr_closed
noncomputable def c3818 : VerifiedNonhalting4 := ⟨c3818M,
  GhostNGram.check_neverHalts c3818M c3818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3818t_closed)⟩
noncomputable def c3819M : Machine 4 := unpackMachine4 18019349597
noncomputable def c3819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd30f8cf1f3c4cfd33f3cfc00c3030f0c00f1
noncomputable def c3819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff00fc3f0ff8ffefff8cff
noncomputable def c3819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3819tl c3819tr
noncomputable def c3819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3819t⟩
theorem c3819tl_closed : every (GhostNGram.checkLocal c3819M c3819S 1) c3819tl.values = true := by
  decide +kernel
theorem c3819tr_closed : every (GhostNGram.checkLocal c3819M c3819S 1) c3819tr.values = true := by
  decide +kernel
theorem c3819t_closed : every (GhostNGram.checkLocal c3819M c3819S 1) c3819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3819tl c3819tr (by decide +kernel) c3819tl_closed c3819tr_closed
noncomputable def c3819 : VerifiedNonhalting4 := ⟨c3819M,
  GhostNGram.check_neverHalts c3819M c3819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3819t_closed)⟩
noncomputable def c3820M : Machine 4 := unpackMachine4 18211349597
noncomputable def c3820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fecff8cfdf3f4c3ef3f00f100c3c3033f30f1
noncomputable def c3820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3fff00fc3ffff8003c00ccff
noncomputable def c3820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3820tl c3820tr
noncomputable def c3820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3820t⟩
theorem c3820tl_closed : every (GhostNGram.checkLocal c3820M c3820S 1) c3820tl.values = true := by
  decide +kernel
theorem c3820tr_closed : every (GhostNGram.checkLocal c3820M c3820S 1) c3820tr.values = true := by
  decide +kernel
theorem c3820t_closed : every (GhostNGram.checkLocal c3820M c3820S 1) c3820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3820tl c3820tr (by decide +kernel) c3820tl_closed c3820tr_closed
noncomputable def c3820 : VerifiedNonhalting4 := ⟨c3820M,
  GhostNGram.check_neverHalts c3820M c3820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3820t_closed)⟩
noncomputable def c3821M : Machine 4 := unpackMachine4 18339349597
noncomputable def c3821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e0ff80f133f7cfdf0f0cfc00c3c3030f3cfc
noncomputable def c3821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fffffbc0330fccff
noncomputable def c3821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3821tl c3821tr
noncomputable def c3821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3821t⟩
theorem c3821tl_closed : every (GhostNGram.checkLocal c3821M c3821S 1) c3821tl.values = true := by
  decide +kernel
theorem c3821tr_closed : every (GhostNGram.checkLocal c3821M c3821S 1) c3821tr.values = true := by
  decide +kernel
theorem c3821t_closed : every (GhostNGram.checkLocal c3821M c3821S 1) c3821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3821tl c3821tr (by decide +kernel) c3821tl_closed c3821tr_closed
noncomputable def c3821 : VerifiedNonhalting4 := ⟨c3821M,
  GhostNGram.check_neverHalts c3821M c3821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3821t_closed)⟩
noncomputable def c3822M : Machine 4 := unpackMachine4 18403349597
noncomputable def c3822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e03f8cfd30f7c3df3f4cfcf3f0c3c00c3c30f0f00f1
noncomputable def c3822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc0330fcffef3f83fefffbc3f
noncomputable def c3822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3822tl c3822tr
noncomputable def c3822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3822t⟩
theorem c3822tl_closed : every (GhostNGram.checkLocal c3822M c3822S 1) c3822tl.values = true := by
  decide +kernel
theorem c3822tr_closed : every (GhostNGram.checkLocal c3822M c3822S 1) c3822tr.values = true := by
  decide +kernel
theorem c3822t_closed : every (GhostNGram.checkLocal c3822M c3822S 1) c3822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3822tl c3822tr (by decide +kernel) c3822tl_closed c3822tr_closed
noncomputable def c3822 : VerifiedNonhalting4 := ⟨c3822M,
  GhostNGram.check_neverHalts c3822M c3822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3822t_closed)⟩
noncomputable def c3823M : Machine 4 := unpackMachine4 18467349597
noncomputable def c3823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e33f7cfd30fbcfc00c3c3033f00f1
noncomputable def c3823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3ffbffef00ccff
noncomputable def c3823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3823tl c3823tr
noncomputable def c3823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3823t⟩
theorem c3823tl_closed : every (GhostNGram.checkLocal c3823M c3823S 1) c3823tl.values = true := by
  decide +kernel
theorem c3823tr_closed : every (GhostNGram.checkLocal c3823M c3823S 1) c3823tr.values = true := by
  decide +kernel
theorem c3823t_closed : every (GhostNGram.checkLocal c3823M c3823S 1) c3823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3823tl c3823tr (by decide +kernel) c3823tl_closed c3823tr_closed
noncomputable def c3823 : VerifiedNonhalting4 := ⟨c3823M,
  GhostNGram.check_neverHalts c3823M c3823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3823t_closed)⟩
noncomputable def c3824M : Machine 4 := unpackMachine4 18531349597
noncomputable def c3824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe33f7cfd30fbcfc00c3c3033f00f1
noncomputable def c3824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ffffbc0330fccff
noncomputable def c3824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3824tl c3824tr
noncomputable def c3824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3824t⟩
theorem c3824tl_closed : every (GhostNGram.checkLocal c3824M c3824S 1) c3824tl.values = true := by
  decide +kernel
theorem c3824tr_closed : every (GhostNGram.checkLocal c3824M c3824S 1) c3824tr.values = true := by
  decide +kernel
theorem c3824t_closed : every (GhostNGram.checkLocal c3824M c3824S 1) c3824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3824tl c3824tr (by decide +kernel) c3824tl_closed c3824tr_closed
noncomputable def c3824 : VerifiedNonhalting4 := ⟨c3824M,
  GhostNGram.check_neverHalts c3824M c3824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3824t_closed)⟩
noncomputable def c3825M : Machine 4 := unpackMachine4 18659349597
noncomputable def c3825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe33f7cfd30fbcfc00c3c3033f00f1
noncomputable def c3825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffffbc33f0ffcff
noncomputable def c3825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3825tl c3825tr
noncomputable def c3825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3825t⟩
theorem c3825tl_closed : every (GhostNGram.checkLocal c3825M c3825S 1) c3825tl.values = true := by
  decide +kernel
theorem c3825tr_closed : every (GhostNGram.checkLocal c3825M c3825S 1) c3825tr.values = true := by
  decide +kernel
theorem c3825t_closed : every (GhostNGram.checkLocal c3825M c3825S 1) c3825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3825tl c3825tr (by decide +kernel) c3825tl_closed c3825tr_closed
noncomputable def c3825 : VerifiedNonhalting4 := ⟨c3825M,
  GhostNGram.check_neverHalts c3825M c3825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3825t_closed)⟩
noncomputable def c3826M : Machine 4 := unpackMachine4 18851349597
noncomputable def c3826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe33f7cfd30fbcfc00c3c3033f00f1
noncomputable def c3826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffffbc33f0ffcff
noncomputable def c3826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3826tl c3826tr
noncomputable def c3826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3826t⟩
theorem c3826tl_closed : every (GhostNGram.checkLocal c3826M c3826S 1) c3826tl.values = true := by
  decide +kernel
theorem c3826tr_closed : every (GhostNGram.checkLocal c3826M c3826S 1) c3826tr.values = true := by
  decide +kernel
theorem c3826t_closed : every (GhostNGram.checkLocal c3826M c3826S 1) c3826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3826tl c3826tr (by decide +kernel) c3826tl_closed c3826tr_closed
noncomputable def c3826 : VerifiedNonhalting4 := ⟨c3826M,
  GhostNGram.check_neverHalts c3826M c3826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3826t_closed)⟩
noncomputable def c3827M : Machine 4 := unpackMachine4 18979349597
noncomputable def c3827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe33f7cfd30fbcfc00c3c3033f00f1
noncomputable def c3827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffffbc33f0ffcff
noncomputable def c3827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3827tl c3827tr
noncomputable def c3827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3827t⟩
theorem c3827tl_closed : every (GhostNGram.checkLocal c3827M c3827S 1) c3827tl.values = true := by
  decide +kernel
theorem c3827tr_closed : every (GhostNGram.checkLocal c3827M c3827S 1) c3827tr.values = true := by
  decide +kernel
theorem c3827t_closed : every (GhostNGram.checkLocal c3827M c3827S 1) c3827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3827tl c3827tr (by decide +kernel) c3827tl_closed c3827tr_closed
noncomputable def c3827 : VerifiedNonhalting4 := ⟨c3827M,
  GhostNGram.check_neverHalts c3827M c3827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3827t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
