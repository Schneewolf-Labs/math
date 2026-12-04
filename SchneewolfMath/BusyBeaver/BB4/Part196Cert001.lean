import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c42M : Machine 4 := unpackMachine4 1579847257
noncomputable def c42tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc8ff2c3cbc3203c83f233c40f1c3c700c00c303000c7cf1
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc03000f003303f3fe3ffbcfef0f8cfe0ffbffe
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c42t⟩
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 1707847257
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cb0f233cbc3233c7cf103c80f100c70313030030c0c300cf0330f1
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccff00cffefff8c0f0ff8cfef3fbff2cfc8ff2f0fb3fe
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 1835847257
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc80f2f3c7c32c3c80f1c3c700c00c303000c4cf1
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc033ffbffe303fcfe0ffbc3effc8c3e33fb3fe
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 1899847257
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc80f2f3c7c32c3c80f1c3c700c00c303000c4cf1
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0ffffbc03f03c3fecff8cfeffcbc3ef3f8ffe
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 2091847257
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f20fcbc3233c7cf103cbc3103c700c00c303000c70f1
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc333ffbffe303fcfe0ffbc3e3fcbff233fb3fe
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 2155847257
noncomputable def c47tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc80f2f3c7c32c3c80f1c3c700c00c303000c4cf1
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffffbc33303c3fecff8cfeffcbc3ef3f8ffe
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c47t⟩
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tl.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 2219847257
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc80f2f3c7c32c3c80f1c3c700c00c303000c4cf1
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffffbc33303c3fecff8cfeffcbc3ef3f8ffe
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 2475847257
noncomputable def c49tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc80f2f3c7c32c3c80f1c3c700c00c303000c4cf1
noncomputable def c49tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffffbc33303c3fecff8cfeffcbc3ef3f8ffe
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c49t⟩
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tl.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tr.values = true := by
  decide +kernel
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 2539847257
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc80f2f3c7c32c3c80f1c3c700c00c303000c4cf1
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffffbc33303c3fecff8cfeffcbc3ef3f8ffe
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 1327047257
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8cf1f3c40f200c40f100c3030c0330f1
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fffe303cccf0ffb3fecfc8ff2ffc8ffe
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 1333479257
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf068003ec10001dbee8755870003ea99c100000a07145007dc5c3c100000a04000000328156263edf703138000040c000e3edf7020d80000180000000006030e5000018001e00001030145007dc5c
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1589800387700283edd5bd58a0fb756f9c1a000205d587000050f3c1a000205c0038003817c4e001f6edb13800056a201e001f6ed80000065382a2b1dbee9368ac000377501e00015a8a8ac007d9ba
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2681804439233) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xfa3edc0018000), (unpackWindows 13 3 5 0x515856280051589e27001e0ac3a7069e0dc5140a280038000), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 2) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2681804439233) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 1333559257
noncomputable def c53tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1d20e36c80c00748d8db203087d20000080c0074838d7203001d23635c80c00000d8d70c0000003636c3000000000000c01c44a0000030048f4800000c0001d20000080c
noncomputable def c53tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x21529736371b1c44a5cd8dc5c2152800e371b0064a0038dc6c0001c38db8521221f0e36e14821f48d8d7348087d20e35c83421f48d8d720d1c44a0038dc5c
noncomputable def c53tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2002364255520) c53tlll c53tllr
noncomputable def c53tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x8d70c5010000236c314047488000005017d2200000140400000000c50171128d8d735c0854a3635cd707112838d735c0854a0e35cd700192838d735c0064a3635cd70
noncomputable def c53tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x7d22000e37d7400078d7363494887e35cd8d2474880038df5d0006635cd8ca4748f0000e34929c4400038ca4a7118d7363294885635cd8ca5f48f0000e349
noncomputable def c53tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2377668893) c53tlrl c53tlrr
noncomputable def c53tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 6916455062636) c53tll c53tlr
noncomputable def c53trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1529c8d73518d64a7235cd4635529c0000d18d64a7000034635129c8d73518d1d22236e155f5f4888db8557d7d22173637d7474880038df6d1d22173637db5129c0000d18d
noncomputable def c53trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x64a7000e35d1887d20038db3e44a7000e35d19529c0038d7460074800053c8887d200014f220000170c51c0800006c3147020000173636c7801d20038db3e
noncomputable def c53trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 3229442) c53trll c53trlr
noncomputable def c53trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x7d23c0000485df4885cd8d77e29c440000283c748f000012177d22173635d5800005cd8d76654a7173635d19929c5cd8d7461d22173635d5874885cd8d77e
noncomputable def c53trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x4887e35cd4a3d22153636ca8700064d8db2a1d221f0000d28f29c44d8d728dd22150e36ca870001e35c3485c00078db0d21729c4438d728dc00190e36ca87
noncomputable def c53trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 30064824855) c53trrl c53trrr
noncomputable def c53tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 301937758623558) c53trl c53trr
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128129022091101) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0x173630038cd8db0e36cd8d70e35e35cd8db0e35c30000c0000), (unpackWindows 18 3 6 0x4887d929c54a71129c00065221521f4801d229c45f48f1d23c064a21529c44a7d22074880001c0000), c53t⟩
theorem c53tlll_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tlll.values = true := by
  decide +kernel
theorem c53tllr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tllr.values = true := by
  decide +kernel
theorem c53tll_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2002364255520) c53tlll c53tllr (by decide +kernel) c53tlll_closed c53tllr_closed
theorem c53tlrl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tlrl.values = true := by
  decide +kernel
theorem c53tlrr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tlrr.values = true := by
  decide +kernel
theorem c53tlr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2377668893) c53tlrl c53tlrr (by decide +kernel) c53tlrl_closed c53tlrr_closed
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 6916455062636) c53tll c53tlr (by decide +kernel) c53tll_closed c53tlr_closed
theorem c53trll_closed : every (GhostNGram.checkLocal c53M c53S 2) c53trll.values = true := by
  decide +kernel
theorem c53trlr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53trlr.values = true := by
  decide +kernel
theorem c53trl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 3229442) c53trll c53trlr (by decide +kernel) c53trll_closed c53trlr_closed
theorem c53trrl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53trrl.values = true := by
  decide +kernel
theorem c53trrr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53trrr.values = true := by
  decide +kernel
theorem c53trr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 30064824855) c53trrl c53trrr (by decide +kernel) c53trrl_closed c53trrr_closed
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 301937758623558) c53trl c53trr (by decide +kernel) c53trl_closed c53trr_closed
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 2) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128129022091101) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 1336671257
noncomputable def c54tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3c2c002e6e5b0b000b9b90000000ca04f0400002816c2c0000a040005775281836001eed90078007bb5401e1baeed50078000040c000000006020d8000018083600002cb20d86ebbb64
noncomputable def c54tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6c2c000ddb4f0b0f7576d6c1b5dd7704003d775dc13c1b5dd7704f0b000376d3c1a3dd7705b068003dc1000e3dd7705b0b57799b96c2c3de66e4f0b57799b93c1a000f705b068f75dc1
noncomputable def c54tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1033761167801) c54tll c54tlr
noncomputable def c54trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x859dbaef35a0d800056da8361baeeada0d8007bab601e1baeeada167007bcd601e00015a8a167000058e0001baeea7800000653823c2d5dd5db5b0b577576d0001ba94e08078007bab6
noncomputable def c54trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3c1b5de613db06d77984f3c1a3de613cf06800b84f6c1a002e13db068f7984f000e3dd605db068000817000e000e05e0d86f336da836005cdb680786f336da3c1a000205c003d775817
noncomputable def c54tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32213776090) c54trl c54trr
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1858394871661) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6ebb00f75de47bcd7751eea002c0018000), (unpackWindows 8 3 5 0x6c2c785a0d800f06c1a78340038000), c54t⟩
theorem c54tll_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tll.values = true := by
  decide +kernel
theorem c54tlr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tlr.values = true := by
  decide +kernel
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1033761167801) c54tll c54tlr (by decide +kernel) c54tll_closed c54tlr_closed
theorem c54trl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trl.values = true := by
  decide +kernel
theorem c54trr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trr.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32213776090) c54trl c54trr (by decide +kernel) c54trl_closed c54trr_closed
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 2) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1858394871661) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 1336751257
noncomputable def c55tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15dd4a04f0400002810000000ca04078007bb54000000006020d8000018001e000010300786ebbb54
noncomputable def c55tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c2c000dfb4f0b0f799cd3c2d5de67340038f75dc13c2c3de66f4f0b57799bd3c1a000f704f0b00199cd
noncomputable def c55tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1033744988605) c55tll c55tlr
noncomputable def c55trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e001eead807800056a285a600032ba167800058e3c2d5dd5fb400000653820001ba94e080006ebba9e
noncomputable def c55trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf5dd605c0038003817000e3dd605e169eebbce6859fbaef35a1698000ce685a601ef398f068000817
noncomputable def c55tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2295526309078) c55trl c55trr
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1033761150957) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x375d807baeea3dd40018000), (unpackWindows 5 3 5 0x1e1601e078340038000), c55t⟩
theorem c55tll_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tll.values = true := by
  decide +kernel
theorem c55tlr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tlr.values = true := by
  decide +kernel
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1033744988605) c55tll c55tlr (by decide +kernel) c55tll_closed c55tlr_closed
theorem c55trl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55trl.values = true := by
  decide +kernel
theorem c55trr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55trr.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2295526309078) c55trl c55trr (by decide +kernel) c55trl_closed c55trr_closed
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 2) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1033761150957) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 1535047257
noncomputable def c56t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33f3fc3cc03c0fc300ff8c3fe0ff0cc0f20c3c730f1c00c40030300c0c00c003c403f2
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 2) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 1855047257
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x128ca2780000065382000128a0e080005a283823b940000a04000000328100000000601cd7000018001dc0001430ee68003ab9
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe3ac6cec0038003717000f194648c003c6d19230001194500c00046d1403000158da27807700056aa01dc01d62d8ee68000717
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94578846) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x563600eb68ca51946d11d6319440018000), (unpackWindows 4 3 5 0x1dc77340038000), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 2) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94578846) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 1365447277
noncomputable def c58tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7736f06a801dcdbc14300770eb06a854dc3ac1aa0077000050c0000000060147400001800000dbc0601537000050c
noncomputable def c58tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf7836ee4003d60dbb972a75836ee40005e0328154dc3ac14d153736f05340000000ca05ca38003aa1
noncomputable def c58tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457930569384) c58tll c58tlr
noncomputable def c58trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xee541b79c29b9401d607800041b781e9b9401d670800040653823b940000e0a6e5000038200000194e08ee5007581e
noncomputable def c58trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x72a77835d7dca9800375772a75835d7c00380037173b9506de13a6e541b784e728e000100c003de03717
noncomputable def c58tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2672880744898) c58trl c58trr
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1969743780793) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x41b700eadbc07585e0dac1b780c0018000), (unpackWindows 8 3 5 0x72a6a9b80774dca3b94e51c0038000), c58t⟩
theorem c58tll_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tll.values = true := by
  decide +kernel
theorem c58tlr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tlr.values = true := by
  decide +kernel
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457930569384) c58tll c58tlr (by decide +kernel) c58tll_closed c58tlr_closed
theorem c58trl_closed : every (GhostNGram.checkLocal c58M c58S 2) c58trl.values = true := by
  decide +kernel
theorem c58trr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58trr.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2672880744898) c58trl c58trr (by decide +kernel) c58trl_closed c58trr_closed
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 2) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1969743780793) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 1397447277
noncomputable def c59tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ca38003aa1000f58b6ee407736f36a80000000ca040005e2328101dc000143007736f150c0000000060147400001800000dbc46000770eb16a8
noncomputable def c59tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38003717000f788dc5cee545b79c63b9536de719ca380004033b9401d627800045b789e3b940000e08000006538200011194e080004db789e
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038539705) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x136de2db80756de6dbc4758de6dac5b788c0018000), (unpackWindows 5 3 5 0xee3b94e51c0038000), c59t⟩
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tl.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tr.values = true := by
  decide +kernel
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 2) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038539705) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 1400647277
noncomputable def c60tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x24a38003ca1958e000f284fb90079b54dee401e6d50000000328101e400014337b90000b34000000006014740000180b1d000006037b90003b44
noncomputable def c60tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdcac0001a38f250000382dcac0000e080000065382dee401c5f64fb90f357d93ee40035f677b9000d7d93ee401c5f677b90f357d9
noncomputable def c60tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32496637865) c60tll c60tlr
noncomputable def c60trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfbde6afdcadef79abf72b7bd8e2fdca000f9abf72807de6afdcadef606bf72807d8e2fdcadcac01e6a7807d81afdca3ef606bf728fbd8e2fdca
noncomputable def c60trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdef63cd64ff7bd807193f01f63cd64fcfbd8f3593f3ef600364ff7bd800d93f928e000100e5638000403000e000e45cfbd807193f
noncomputable def c60tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3791113959654) c60trl c60trr
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1040724761246) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3c8f3500e200340018000), (unpackWindows 12 3 5 0xdef67dec07dee56dee47dc80791e4a958f251c0038000), c60t⟩
theorem c60tll_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tll.values = true := by
  decide +kernel
theorem c60tlr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tlr.values = true := by
  decide +kernel
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32496637865) c60tll c60tlr (by decide +kernel) c60tll_closed c60tlr_closed
theorem c60trl_closed : every (GhostNGram.checkLocal c60M c60S 2) c60trl.values = true := by
  decide +kernel
theorem c60trr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60trr.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3791113959654) c60trl c60trr (by decide +kernel) c60trl_closed c60trr_closed
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 2) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1040724761246) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 1413447277
noncomputable def c61tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3cbcf1c3c4cf100cb0ccc0c700c00c303003300f1
noncomputable def c61tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfff38c03f03c3cecf3bff2cfc8ff20038fce
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c61t⟩
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tl.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tr.values = true := by
  decide +kernel
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 1419847277
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc8cf2f3c4032f3c80f1c3c700c00c3030c0c4cf1
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfff38c03f03c3cecf380ceffc800ec338fce
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 1423047277
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf20fc803233c7cf133cb03103c400c00c3030c0330f1
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff03c0cfc33cfceff383ce3fcbff2cf38c03
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 1429447277
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f1c00c8c031003c700f103c330f0c000c3c03030030cf0c
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33c30033c03c30cf30fc833cecc3c803f2c0fcb33ce
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 2) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 1435847277
noncomputable def c65tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x93f6000fb264fc007dbd193f00000a04000000328151f6000fb25fb90003874fee4000e1d1fb9000018000000000600fb9000018001e400014314740000281
noncomputable def c65tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7ee40031f0bfb9000c7c201e43ed28f9fb90fb4a3efee43ed28f8f250fb4a1e928e00176880000065382dff001f6f44f250000382dca0000183807976947aa
noncomputable def c65tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1098438400977) c65tll c65tlr
noncomputable def c65trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x928e01f69b8f27807da6e01fe3edf789fbf8fb7de2fefe3edf78b7278005de23c9e3edf78b7fdf694fca93f7da53f28ffdf694fca3c9e001778b7278fb7de2
noncomputable def c65trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ff601f657f7fd807d95f7efe3ed314ffbf8fb4c5393f601f657f7278000c333c9e3ed314e4fd8000917928e000100d47d8000917000e000e45c07f8fb4c53
noncomputable def c65tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3790174935662) c65trl c65trr
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1063866314) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xfa3ed00018000), (unpackWindows 16 3 5 0xfefefdfc07feffb3ff727ed47dff727ee403cb7279e4f3c95251c0038000), c65t⟩
theorem c65tll_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tll.values = true := by
  decide +kernel
theorem c65tlr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tlr.values = true := by
  decide +kernel
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1098438400977) c65tll c65tlr (by decide +kernel) c65tll_closed c65tlr_closed
theorem c65trl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65trl.values = true := by
  decide +kernel
theorem c65trr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65trr.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3790174935662) c65trl c65trr (by decide +kernel) c65trl_closed c65trr_closed
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 2) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1063866314) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 1439047277
noncomputable def c66tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c40f1c3333cc00c43f0cfc00f000c3030c3c300c
noncomputable def c66tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f203cb0f233c8ff1ffc43f133c7cf1cfc4032
noncomputable def c66tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c66tll c66tlr
noncomputable def c66trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c303ff38003c00c3cecf3800e3fcbff20338fce
noncomputable def c66trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33c30fcc3cc0f3c0ff03f03cf0f
noncomputable def c66tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c66trl c66trr
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c66t⟩
theorem c66tll_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tll.values = true := by
  decide +kernel
theorem c66tlr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tlr.values = true := by
  decide +kernel
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c66tll c66tlr (by decide +kernel) c66tll_closed c66tlr_closed
theorem c66trl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66trl.values = true := by
  decide +kernel
theorem c66trr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66trr.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c66trl c66trr (by decide +kernel) c66trl_closed c66trr_closed
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 1451847277
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f233c8032f0cbcf233c40f1c3c700c00c3030c0c7cf1
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc03fff8c03f03c3fecff8cfeffcbc3ef3f8ffe
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 1455047277
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c8cf1f3c4032c0c40f100c3030c0330f1
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fffe300fc0f0ffb3fecfc8ff2ffc8ffe
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 1461447277
noncomputable def c69tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7837776a83f60ddddaa0000377591c01e03dddaa0fd80f776a801e00001430078377550c00000000600f9800001800000ddd4600f050f7591c
noncomputable def c69tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x786eed7a951f2000f70400000032810001ba8ca040006eed2813c143dddb2000037776c83f603ddd4d007837775343f60dddd4d14740000281
noncomputable def c69tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32228472116) c69tll c69tlr
noncomputable def c69trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf055dbbbd6002576eef5a0a38005ca2000f76bfb0a0a9007bbd600015194e080005da538201fbbbb7704f05000038200000194e080005dbba9e
noncomputable def c69trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3eeed81701fbbbb60fd47c8000817000e000e05c003eea3817828e01eeb98003ddbbaf6ec1401eef78f055dbbbdeec1576eef7a0a38000403
noncomputable def c69tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032134835166) c69trl c69trr
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1055841729) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5dbb00f6dddc7bbb775dddbba8c0018000), (unpackWindows 8 3 5 0x1faa3e4fd800f03c15051c0038000), c69t⟩
theorem c69tll_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tll.values = true := by
  decide +kernel
theorem c69tlr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tlr.values = true := by
  decide +kernel
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32228472116) c69tll c69tlr (by decide +kernel) c69tll_closed c69tlr_closed
theorem c69trl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trl.values = true := by
  decide +kernel
theorem c69trr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trr.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032134835166) c69trl c69trr (by decide +kernel) c69trl_closed c69trr_closed
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 2) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1055841729) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 1467847277
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc8cf2f3c80f2f3c4032c3cb0f1c0c40f1c330030c0c300ccf30cf1
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03cc03303cccf3ff83fecff803e3fcbff203fbffe
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 1474247277
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fff2cfc8ff2300c032c0c80f100c300cc3c43f2
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 1538247277
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfc00fff2000cc03cfc80320fc80f100c300cc3c4ff2
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 1666247277
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fff2cfc8ff2300f0f100cb00c00c000c03c43f2
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 1730255277
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfffcb3f23fc8c0300c800dc0340f100c300cc3c43f2
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 1730271277
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfffcb3f23fc8c0300c800dc0340f100c300cc3c43f2
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 1730335277
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc3c403dc0f4c0c00c0c30c0300f1
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffc8c03333f3f200cb0320fc8ff2
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 1730351277
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c0f4c3df0f70f100c300c03c403d
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf300fc03333cff2f0c83f2cfcbff2
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 1730359277
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfffcb3f23fc8c0300c803dc0f40f100c300cc3c43f2
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 1730383277
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003200fcbc0f1000f7003d003c700f1000c0c00cf0030c0f1
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33c30030c33f30cfccfc8f3f230fcbc3f20cfcbf3f2
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 2) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 1813447277
noncomputable def c80tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x54dcdbc1aa007702906a854dc0a41aa007736f06a801dcdbc143007701106a80000000060000036f018001dc000143153701106a8
noncomputable def c80tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x72a77836ee4003d20dbb972a74836ee4003de0dbb90001780ca04003a20dbb954dc0a414d153736f05340000000ca05ca9a20dbb9
noncomputable def c80tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457874076980) c80tll c80tlr
noncomputable def c80trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b94005213a6e500149c23b9506de70a6e541b79c29b94002207800041b781e00000194e0800040653823b94002207a6e500089c2
noncomputable def c80trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x72a77835d7dca98000a5372a68835d7dca9d20d75f000e000dc5c003de037173b9506de13a6e541b784e728e000100dca98000a23
noncomputable def c80tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2672811919438) c80trl c80trr
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023544394626) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x836e0051b78029002217836906a20d0011780c0018000), (unpackWindows 7 3 5 0xe54d53700ee9b9477280038000), c80t⟩
theorem c80tll_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tll.values = true := by
  decide +kernel
theorem c80tlr_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tlr.values = true := by
  decide +kernel
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457874076980) c80tll c80tlr (by decide +kernel) c80tll_closed c80tlr_closed
theorem c80trl_closed : every (GhostNGram.checkLocal c80M c80S 2) c80trl.values = true := by
  decide +kernel
theorem c80trr_closed : every (GhostNGram.checkLocal c80M c80S 2) c80trr.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2672811919438) c80trl c80trr (by decide +kernel) c80trl_closed c80trr_closed
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 2) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023544394626) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 1845447277
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf59b6ae400000032810001588ca04003a22dab901dcdac543007701116a80000000060000036b118001dc000143007736b36a8
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf588dc5cee54db59c6728e000100c0038003717000116d62780004db589e00000194e0800044653823b940022278ee545b59c6
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023544394626) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x136d62dab6b36d620446b36a22d0011588c0018000), (unpackWindows 4 3 5 0x1dc77280038000), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 2) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023544394626) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 1848647277
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f230fcbc0f1c00c803f2003c700f1000c0c00cf0030c0f1
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33c30030c33f30cffcfc8003e0cfcb33f23cfcb003e
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 2) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 1858247277
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf003fff2300f00fcfc80320fc80f100c300cc3c4ff2
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 1986255277
noncomputable def c84t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf30ccccf3fc83f2cfcbff2f3370f1333700c00c3c3003c4032
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c84t⟩
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  decide +kernel
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 1986279277
noncomputable def c85t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333fff2cfc8ff230cc0323337ccd03c4030f0c300cc3c43f2
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c85t⟩
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  decide +kernel
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 1986335277
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f7c0c00c3c30c0300f1
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc33333cff2c0c83f2cfcbff2
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 2053447277
noncomputable def c87t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf30ccccf3338ff2ffcbcce0fcb0f100cbc3100c300c03c73f2
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c87t⟩
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  decide +kernel
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 2059847277
noncomputable def c88t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc33333ccceffcb00ef33b3f200c83f203c4030c033c31c3c4ff2
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c88t⟩
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  decide +kernel
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 2063047277
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333fcceffc8cce30cf3f200c83f203c4030c033c31c3c4ff2
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 2069447277
noncomputable def c90tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3bd80f745343c143dd1b23b0500b891c3f603dd14d2fd80f7453455e00001430f0500b891c00000000602578000018001e00001432f0500b891c
noncomputable def c90tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3c140000e0afd86e8d7a9ef61ba35ea552b8003dc101e1ba35ea55786e8d7a9ec143dd1b2147480002810000000ca04fd86e8d7a9
noncomputable def c90tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3231173789384) c90tll c90tlr
noncomputable def c90trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xec1401eef48fded1afec2bf7b46bfb0bbded1afec282af46bfb0807ed1afec200000194e0a0a38005c26000f46bfb0957ed1afec2
noncomputable def c90trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x82ae000e1bcfdeee8d83fbf7bba360ffbdeee8d83f000e000e05c07eee8d83f82a40016f8a0a3800048354ae000205d57eee8d83f
noncomputable def c90tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244389354078) c90trl c90trr
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3231157584770) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3d8f74dd1a00140018000), (unpackWindows 19 3 5 0x1def6fde9fbd55fa03f552bc15782a5dec2fd81fb055e003c3b055e0a3c15051c0038000), c90t⟩
theorem c90tll_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tll.values = true := by
  decide +kernel
theorem c90tlr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tlr.values = true := by
  decide +kernel
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3231173789384) c90tll c90tlr (by decide +kernel) c90tll_closed c90tlr_closed
theorem c90trl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trl.values = true := by
  decide +kernel
theorem c90trr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trr.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244389354078) c90trl c90trr (by decide +kernel) c90trl_closed c90trr_closed
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 2) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3231157584770) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 2075847277
noncomputable def c91tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1ea59ce764f9a96739d9736a001676407a80b39d93e6a02ce76407a96769c101eb39da705474800028100000000600077000050c0000000ca0407ada769c1
noncomputable def c91tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4ed081e3b9402da078000006538200016840e080004ed038201eb3b4e764f9aced39d93e6b39ce76407ada739d93e6b69ce764ee50000382
noncomputable def c91tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32965605849) c91tll c91tlr
noncomputable def c91trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf69ced5807cda73b5601f259ced58003ce73b5601f339ced58003ced0cba3b9a02ced5807716d06aa000169da079ca38005b2601dc59da0d80039673b56
noncomputable def c91trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3da76ac301f369dab0c07c9676ac3000f39dab0c07cce76ac3000f3b42b0cee680b6ac3000f39da199ca38000483000e000dc5c0039676ac3
noncomputable def c91tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1022180182) c91trl c91trr
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82274334) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5a769cec59d805b4ed3b4e739ccb3980b39da000140018000), (unpackWindows 7 3 5 0x3e40771dcd3b94e51c0038000), c91t⟩
theorem c91tll_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tll.values = true := by
  decide +kernel
theorem c91tlr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tlr.values = true := by
  decide +kernel
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32965605849) c91tll c91tlr (by decide +kernel) c91tll_closed c91tlr_closed
theorem c91trl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trl.values = true := by
  decide +kernel
theorem c91trr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trr.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1022180182) c91trl c91trr (by decide +kernel) c91trl_closed c91trr_closed
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 2) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82274334) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 2079047277
noncomputable def c92tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c70cccf30c310fc33f000c00f0c3c300c
noncomputable def c92tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffc80320fcb3f2cfc4ff133c7cf10fc7ff1
noncomputable def c92tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c92tll c92tlr
noncomputable def c92trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303330ccfceff38033f3383ce033b0ce333b3ce
noncomputable def c92trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccf0c3f30fccccf33fcccf0f
noncomputable def c92tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c92trl c92trr
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c92t⟩
theorem c92tll_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tll.values = true := by
  decide +kernel
theorem c92tlr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tlr.values = true := by
  decide +kernel
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c92tll c92tlr (by decide +kernel) c92tll_closed c92tlr_closed
theorem c92trl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92trl.values = true := by
  decide +kernel
theorem c92trr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92trr.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c92trl c92trr (by decide +kernel) c92trl_closed c92trr_closed
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 2085447277
noncomputable def c93tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cb0f100cbc3100c300cf0300f1
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc33333ccfecfc8ff2ffcbcfe
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c93t⟩
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tl.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 2091847277
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f200cbc320fc80f100c300cf0c70f1
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333fcfeffcbc3e33f8c33
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 2095047277
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc8cf1f3c4032f0c40f100c3030c0330f1
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fffe30cfc0f0ffb3feffc8cfef3f8ffe
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 2101447277
noncomputable def c96tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfd837776a801e002dd4d007800b76a83f6002ddaa007837776a801e0ddd5430000377591c00000000600000377518001e00001430f0500b991c
noncomputable def c96tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x396eddc101fa5bb77040006ea32810001bbb4a0407816ed7a90000ddddb21474800028101e0dddd4d0fd837775343c1402ddb200000003281
noncomputable def c96tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1088774960436) c96tll c96tlr
noncomputable def c96trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x95dbbbd63c140016f7a0a38005ca6000f76bfb08f055dbbbd600015194e080005da538201fbbbb7704f05000038200000194e080005dbba9e
noncomputable def c96trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7e96ed83f01fbbbb60fc003eea3817000e5bb605c003eeed817000f76eebda0a380004833c1576eef7bb055dbbbde82a40016f980038003817
noncomputable def c96tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4055791328222) c96trl c96trr
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1055841729) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2eddb777016eddd777696ed000bba8c0018000), (unpackWindows 7 3 5 0x3f4fd800f03c15051c0038000), c96t⟩
theorem c96tll_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tll.values = true := by
  decide +kernel
theorem c96tlr_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tlr.values = true := by
  decide +kernel
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1088774960436) c96tll c96tlr (by decide +kernel) c96tll_closed c96tlr_closed
theorem c96trl_closed : every (GhostNGram.checkLocal c96M c96S 2) c96trl.values = true := by
  decide +kernel
theorem c96trr_closed : every (GhostNGram.checkLocal c96M c96S 2) c96trr.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4055791328222) c96trl c96trr (by decide +kernel) c96trl_closed c96trr_closed
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 2) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1055841729) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 2107847277
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f2c3c83f200c8cf1f3c40f203c73ccf0c700c00c3030c3330f1
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcf303fffe30ccccfcffbcfe0ff80feffc803e33f8ffe
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 2114247277
noncomputable def c98t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf30ccff2ffcbc330fc8032f0c80f100c300cc3c73f2
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c98t⟩
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  decide +kernel
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 2178247277
noncomputable def c99t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc333fcbff2f0cc0320fc80f100c300cc3c73f2
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c99t⟩
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  decide +kernel
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 2319047277
noncomputable def c100tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cc03330cc0f3000c00c00f0c3c300c
noncomputable def c100tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc80320fc8ff1c3c43f1cfc7ff1
noncomputable def c100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c100tll c100tlr
noncomputable def c100trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333f3bfce00cc3ceffc800e033b3ce
noncomputable def c100trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c100trl c100trr
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c100t⟩
theorem c100tll_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tll.values = true := by
  decide +kernel
theorem c100tlr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tlr.values = true := by
  decide +kernel
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c100tll c100tlr (by decide +kernel) c100tll_closed c100tlr_closed
theorem c100trl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100trl.values = true := by
  decide +kernel
theorem c100trr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100trr.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c100trl c100trr (by decide +kernel) c100trl_closed c100trr_closed
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 2325447277
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c803f2c03c4c0f1f03c400ccc0330c00c000c30030f003000f1
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cf0c0cc30cfcc33cf3f2fcfc833f230fcbc3f2ccfc8000e
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 2) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
