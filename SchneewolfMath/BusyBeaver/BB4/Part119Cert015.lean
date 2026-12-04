import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part119
noncomputable def c1184M : Machine 4 := unpackMachine4 1131929537
noncomputable def c1184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdfff00c10f07cfc0ff3c3c00c03f033f0ffc
noncomputable def c1184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0cfcfe0ff8ffef0f80fef0c803e30f8cfe
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1184t⟩
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tl.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tr.values = true := by
  decide +kernel
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 1131969237
noncomputable def c1185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3333f4c3200f83cc00c000c03300c1
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1185t⟩
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185t.values = true := by
  decide +kernel
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 1131969257
noncomputable def c1186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdc3f43c103f4cfdff303cc3f30ff000c03f0ffc00c1
noncomputable def c1186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc330ff8cfef3f8ffef0f803e30f8c323ff7ffdf0c80fe
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1186t⟩
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tl.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tr.values = true := by
  decide +kernel
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 1131969277
noncomputable def c1187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc0fec3f803e30cbc3230f8cfd03070c13f300300f333ccff33cfd
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1187t⟩
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187t.values = true := by
  decide +kernel
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 1131969437
noncomputable def c1188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfbc33f3f40c133f4c323ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1188t⟩
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188t.values = true := by
  decide +kernel
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 1131969457
noncomputable def c1189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3330c803e03040300ff0cfd
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1189t⟩
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  decide +kernel
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 1131969477
noncomputable def c1190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc33f0fbc3200f8cfef3f40c133f4ffc00c03fcfff0c32
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1190t⟩
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190t.values = true := by
  decide +kernel
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 1131969537
noncomputable def c1191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c83c133f7cfd3ff3ffc00c03f00ff00c1
noncomputable def c1191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3fe3ffbffe03f8cfe00f8c3ef0fbcfe
noncomputable def c1191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1191tl c1191tr
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1191t⟩
theorem c1191tl_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tl.values = true := by
  decide +kernel
theorem c1191tr_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tr.values = true := by
  decide +kernel
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1191tl c1191tr (by decide +kernel) c1191tl_closed c1191tr_closed
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 1131969557
noncomputable def c1192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff7ffc03043fc00c03f03ff03c1
noncomputable def c1192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0cfcfe0ff8ffef0f80fef0c803e30f8cfe
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1192t⟩
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tl.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tr.values = true := by
  decide +kernel
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 1131977217
noncomputable def c1193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8ffdfff4c3233f7cfd00c00c10f043fd
noncomputable def c1193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330ff8ffefff8cfe30fbc3e03fbcfe
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1193t⟩
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tl.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tr.values = true := by
  decide +kernel
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 1131985217
noncomputable def c1194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc330ff8cfef3f8ffe00f8c32f0c8cfd00c00c1f3f7c3e
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1194t⟩
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  decide +kernel
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 3819889217
noncomputable def c1195tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1dc3c806ac9001aed80000000c804045801aed8000000006000006bb87905d59aee1f01905801aed8
noncomputable def c1195tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5d5800025a7cbaf70ff315d580d76126ac8035dc2d82ec000349592b0000d2500080d770b48baf70ff31
noncomputable def c1195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 599953247525) c1195tll c1195tlr
noncomputable def c1195tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf2ea00699dd9058009b5722ea00699dc0458009b1f648e000120e0ba8000483ab240026c7eac8001a5f6af960d76b899058000aea5d7daee16faac90000382000800016380026bb85be01160d76b888b38000483
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18656265090) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x6ba006b5dc0000), (unpackWindows 11 3 5 0xbafbcba9175ab25564175657cb6416022c0020000), c1195t⟩
theorem c1195tll_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tll.values = true := by
  decide +kernel
theorem c1195tlr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tlr.values = true := by
  decide +kernel
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 599953247525) c1195tll c1195tlr (by decide +kernel) c1195tll_closed c1195tlr_closed
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tr.values = true := by
  decide +kernel
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18656265090) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 8939841237
noncomputable def c1196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf07f0c03070c10c3330c00c00f0c3c0f0c
noncomputable def c1196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33f0fef0ccccf00f8c3eff04c32f0c80fe
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1196t⟩
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tl.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tr.values = true := by
  decide +kernel
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 8939841257
noncomputable def c1197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf00fbc3303040300c30c32
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1197t⟩
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  decide +kernel
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 8939841297
noncomputable def c1198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff0cc0f30fccc3200c030c030403e
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1198t⟩
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  decide +kernel
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 8939841337
noncomputable def c1199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff200f8c323cc8cf20c30f0c00c000c30300c1
noncomputable def c1199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfffcfc0ff0cff33f3cff0f
noncomputable def c1199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1199tl c1199tr
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1199t⟩
theorem c1199tl_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tl.values = true := by
  decide +kernel
theorem c1199tr_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tr.values = true := by
  decide +kernel
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1199tl c1199tr (by decide +kernel) c1199tl_closed c1199tr_closed
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 8939841377
noncomputable def c1200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e0cf8cf230c8f323fc8f0c0304c0c00c03300c30032
noncomputable def c1200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf033cccff33fff3f03ff33f0ccf33f3cff0f
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1200t⟩
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tl.values = true := by
  decide +kernel
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tr.values = true := by
  decide +kernel
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 8939841397
noncomputable def c1201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf803333c8ff200f80c130c830c00c0c0c3c30f32
noncomputable def c1201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33fff3003fcf3fccc0f30fcfc0f
noncomputable def c1201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1201tl c1201tr
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1201t⟩
theorem c1201tl_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tl.values = true := by
  decide +kernel
theorem c1201tr_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tr.values = true := by
  decide +kernel
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1201tl c1201tr (by decide +kernel) c1201tl_closed c1201tr_closed
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 8939841457
noncomputable def c1202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33333cc3200fb03e03070c100c033cccf0cc1
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1202t⟩
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  decide +kernel
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 8939841477
noncomputable def c1203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333c03e33cbcf2f0ccc32fcf00c10cf003030f3c3c3cf3c32
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1203t⟩
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203t.values = true := by
  decide +kernel
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 8939841497
noncomputable def c1204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf833e3cc8cf23fc8f3c0304c3c00c03300cf0c32
noncomputable def c1204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3fff3f03fcf3fccccf33fcff0f
noncomputable def c1204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1204tl c1204tr
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1204t⟩
theorem c1204tl_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tl.values = true := by
  decide +kernel
theorem c1204tr_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tr.values = true := by
  decide +kernel
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1204tl c1204tr (by decide +kernel) c1204tl_closed c1204tr_closed
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 8939841537
noncomputable def c1205tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f0f3cfcf00fc30f3c3c00c00f00fc033c
noncomputable def c1205tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf23fc8f32fcc8cf20f04c323ff3ffc0307c32
noncomputable def c1205tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1205tll c1205tlr
noncomputable def c1205trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe3ff80fe33fbcfe0cf8f3e00f8c3ef0fbf3e
noncomputable def c1205trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfffcfc0ff0cff33f3cff0f
noncomputable def c1205tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1205trl c1205trr
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1205t⟩
theorem c1205tll_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tll.values = true := by
  decide +kernel
theorem c1205tlr_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tlr.values = true := by
  decide +kernel
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1205tll c1205tlr (by decide +kernel) c1205tll_closed c1205tlr_closed
theorem c1205trl_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205trl.values = true := by
  decide +kernel
theorem c1205trr_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205trr.values = true := by
  decide +kernel
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1205trl c1205trr (by decide +kernel) c1205trl_closed c1205trr_closed
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 8939841577
noncomputable def c1206tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323cf3f3c0307c3c00c003c30f033c
noncomputable def c1206tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3fcbff200f8cf23ccbf3203cbcf2
noncomputable def c1206tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1206tll c1206tlr
noncomputable def c1206trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f3fbc33fccc0fe0cf8f3efcf8cfe
noncomputable def c1206trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0f303fc0f3c3cccf
noncomputable def c1206tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1206trl c1206trr
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1206t⟩
theorem c1206tll_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tll.values = true := by
  decide +kernel
theorem c1206tlr_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tlr.values = true := by
  decide +kernel
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1206tll c1206tlr (by decide +kernel) c1206tll_closed c1206tlr_closed
theorem c1206trl_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206trl.values = true := by
  decide +kernel
theorem c1206trr_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206trr.values = true := by
  decide +kernel
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1206trl c1206trr (by decide +kernel) c1206trl_closed c1206trr_closed
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 8939841597
noncomputable def c1207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf833e3cc8cf23fc8f3c0304c3c00c03300cf0c32
noncomputable def c1207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf033cccff33fff3f03fcf3fccc0f30fcff0f
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1207t⟩
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tl.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tr.values = true := by
  decide +kernel
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 10219889217
noncomputable def c1208tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e030f83c320ccc83f3200c340f0d000c00c30003043032
noncomputable def c1208tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3cfff30c33c3ccf3c3ccfcf33f0ccf3333fcccf3f3
noncomputable def c1208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c1208tl c1208tr
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1208t⟩
theorem c1208tl_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tl.values = true := by
  decide +kernel
theorem c1208tr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tr.values = true := by
  decide +kernel
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c1208tl c1208tr (by decide +kernel) c1208tl_closed c1208tr_closed
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 15339841337
noncomputable def c1209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30c803ef0cfc0c00c000c30300c1
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1209t⟩
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  decide +kernel
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 15339841537
noncomputable def c1210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32fff00c10f07cfc0ff3c3c00c03f033f0ffc
noncomputable def c1210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcffefffbc3333fbcfe30fbc3e03f83fe
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1210t⟩
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tl.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tr.values = true := by
  decide +kernel
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 21739841237
noncomputable def c1211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30c803ef0cc3cc00c000c03300c1
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1211t⟩
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  decide +kernel
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 21739841277
noncomputable def c1212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333fc0fe00f8c3ec3f8c3203070c13f300300f333ccff33c32
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1212t⟩
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  decide +kernel
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 21739841337
noncomputable def c1213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc80c130c8f3233303cc00c03300c30fcc
noncomputable def c1213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcfff3cfff30cfbc33fccfc3f
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1213t⟩
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tl.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tr.values = true := by
  decide +kernel
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 21739841357
noncomputable def c1214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffc330fc803e30fc0c130c83cc00c00cc0c040f2
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1214t⟩
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  decide +kernel
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 21739841377
noncomputable def c1215tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c13f33fcc0307ccc00c03f033303cc
noncomputable def c1215tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbff200fbcf2f0c833233c8ff2
noncomputable def c1215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1215tll c1215tlr
noncomputable def c1215trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffbcfe0ff80fe0cf8f3efcf8cfe
noncomputable def c1215trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0fffc3ff0cccf33fcccff
noncomputable def c1215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1215trl c1215trr
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1215t⟩
theorem c1215tll_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tll.values = true := by
  decide +kernel
theorem c1215tlr_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tlr.values = true := by
  decide +kernel
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1215tll c1215tlr (by decide +kernel) c1215tll_closed c1215tlr_closed
theorem c1215trl_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215trl.values = true := by
  decide +kernel
theorem c1215trr_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215trr.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1215trl c1215trr (by decide +kernel) c1215trl_closed c1215trr_closed
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 21739841397
noncomputable def c1216tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c130c8fccff300c13333ccc00c00f003303cc
noncomputable def c1216tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf803e30fbc3ef3c8ff23ccbf3233cbff2
noncomputable def c1216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1216tll c1216tlr
noncomputable def c1216trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3303cfffef0cc333f3f83fefcf80fe33f8ffe
noncomputable def c1216trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0cfcf3f0fcfff3f0fff3f
noncomputable def c1216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1216trl c1216trr
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1216t⟩
theorem c1216tll_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tll.values = true := by
  decide +kernel
theorem c1216tlr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tlr.values = true := by
  decide +kernel
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1216tll c1216tlr (by decide +kernel) c1216tll_closed c1216tlr_closed
theorem c1216trl_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216trl.values = true := by
  decide +kernel
theorem c1216trr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216trr.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1216trl c1216trr (by decide +kernel) c1216trl_closed c1216trr_closed
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 21739841477
noncomputable def c1217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff3fbc3e33fbc33f0c80c130c8ffc00c03fcfff003e
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1217t⟩
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  decide +kernel
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 21739841497
noncomputable def c1218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff00fbc3303040300ff0c32
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1218t⟩
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  decide +kernel
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 21739841537
noncomputable def c1219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf83c130cbc323ff3ffc00c03f00ff00c1
noncomputable def c1219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffffef0cccfff3f83fef0f80fe33f8ffe
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1219t⟩
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tl.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tr.values = true := by
  decide +kernel
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 21739841577
noncomputable def c1220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff00fbc3333fcc3200c03fc03043f2
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1220t⟩
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  decide +kernel
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 21739841597
noncomputable def c1221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc330fccc3200c03fc030403e
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1221t⟩
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  decide +kernel
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 172193257
noncomputable def c1222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf0400103070c103330cc00c00f0c3c0ccc
noncomputable def c1222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3e03fb0fe30cbc32003700d00c803e
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1222t⟩
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tl.values = true := by
  decide +kernel
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tr.values = true := by
  decide +kernel
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 236193257
noncomputable def c1223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c103330cc00c00f0c3c0ccc
noncomputable def c1223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3e03fb0fe30cbc32003700d00c803e
noncomputable def c1223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1223tl c1223tr
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1223t⟩
theorem c1223tl_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tl.values = true := by
  decide +kernel
theorem c1223tr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tr.values = true := by
  decide +kernel
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1223tl c1223tr (by decide +kernel) c1223tl_closed c1223tr_closed
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 492193257
noncomputable def c1224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c10f04001c0040c103330cc00c00f0c3c0ccc
noncomputable def c1224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe000c03e30f80fe00c8c323f0400dc037c32
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1224t⟩
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tl.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tr.values = true := by
  decide +kernel
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 1068193257
noncomputable def c1225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c103330cc00c00f0c3c0ccc
noncomputable def c1225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330f80fec3fbc32003700d30c803e
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1225t⟩
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tl.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tr.values = true := by
  decide +kernel
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 172233257
noncomputable def c1226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c1c0040c1c3070cc33330f000c00f00330001
noncomputable def c1226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc0303fb0fe000fc3200f8032003700d30c8c3e
noncomputable def c1226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1226tl c1226tr
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1226t⟩
theorem c1226tl_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tl.values = true := by
  decide +kernel
theorem c1226tr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tr.values = true := by
  decide +kernel
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1226tl c1226tr (by decide +kernel) c1226tl_closed c1226tr_closed
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 492233257
noncomputable def c1227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340c10f04ccc00c00f00330001
noncomputable def c1227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c0fe000c03e00c8c32f0c8c3e
noncomputable def c1227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1227tl c1227tr
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1227t⟩
theorem c1227tl_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tl.values = true := by
  decide +kernel
theorem c1227tr_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tr.values = true := by
  decide +kernel
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1227tl c1227tr (by decide +kernel) c1227tl_closed c1227tr_closed
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 556233257
noncomputable def c1228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c0fe000c03e30cbc3230fb00d0f0400d333003003c00cc0304032
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1228t⟩
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  decide +kernel
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 1068233257
noncomputable def c1229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3303f803300f8c32f0c8c3e00340c10f040cc00c00f0333300d
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1229t⟩
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  decide +kernel
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 1196233257
noncomputable def c1230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c80f2003700d30cbccc03040cc00c03f033303c1
noncomputable def c1230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0ccffefff803333fbcfe30fbc3e03f83fe
noncomputable def c1230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1230tl c1230tr
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1230t⟩
theorem c1230tl_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tl.values = true := by
  decide +kernel
theorem c1230tr_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tr.values = true := by
  decide +kernel
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1230tl c1230tr (by decide +kernel) c1230tl_closed c1230tr_closed
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 172273257
noncomputable def c1231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf0700103070c103330cc00c00f0c3c0ccc
noncomputable def c1231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300cc3e03fb0fe30cbc3200f703d00c803e
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1231t⟩
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tl.values = true := by
  decide +kernel
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tr.values = true := by
  decide +kernel
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 428273257
noncomputable def c1232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3043c13330001030700c03330f000c00f000330cc
noncomputable def c1232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe300c03e30f80fe00c8c323f0403dc0f7c32
noncomputable def c1232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1232tl c1232tr
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1232t⟩
theorem c1232tl_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tl.values = true := by
  decide +kernel
theorem c1232tr_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tr.values = true := by
  decide +kernel
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1232tl c1232tr (by decide +kernel) c1232tl_closed c1232tr_closed
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 108313257
noncomputable def c1233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c1cf040c13330001c30700c03330f000c00f000330cc
noncomputable def c1233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30ccc303fb0fe030fc3200f803200f703d30c8c3e
noncomputable def c1233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1233tl c1233tr
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1233t⟩
theorem c1233tl_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tl.values = true := by
  decide +kernel
theorem c1233tr_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tr.values = true := by
  decide +kernel
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1233tl c1233tr (by decide +kernel) c1233tl_closed c1233tr_closed
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 428313257
noncomputable def c1234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f403d0cf43cc00c033003300c1
noncomputable def c1234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c33e030cff230c8f3233c803e
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1234t⟩
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tl.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tr.values = true := by
  decide +kernel
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 556313257
noncomputable def c1235tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c100f4fccff300c13333ccc00c00f003303cc
noncomputable def c1235tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c32f0c8332c3f43fd0cf733d03f73fd
noncomputable def c1235tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1235tll c1235tlr
noncomputable def c1235trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e03fbc3e0cf8f3effc803e33cbcf23fc8c3e
noncomputable def c1235trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fcc30f0cfc3fff80c3f3f83fe3ff8cc3
noncomputable def c1235tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1235trl c1235trr
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1235t⟩
theorem c1235tll_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tll.values = true := by
  decide +kernel
theorem c1235tlr_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tlr.values = true := by
  decide +kernel
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1235tll c1235tlr (by decide +kernel) c1235tll_closed c1235tlr_closed
theorem c1235trl_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235trl.values = true := by
  decide +kernel
theorem c1235trr_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235trr.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1235trl c1235trr (by decide +kernel) c1235trl_closed c1235trr_closed
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 748313257
noncomputable def c1236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf073c10307cccc0070c1c333c0c03330f000c00f03030ccc
noncomputable def c1236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf303cc0fec3fb0f300f8c32f0cb03dff0403d00c8c3e
noncomputable def c1236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1236tl c1236tr
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1236t⟩
theorem c1236tl_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tl.values = true := by
  decide +kernel
theorem c1236tr_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tr.values = true := by
  decide +kernel
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1236tl c1236tr (by decide +kernel) c1236tl_closed c1236tr_closed
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 1068313257
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff70fd0ff703d0f0403d03f7fcc0f30fcc33300300fc00ccf3300c1
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcc3f33fcccf3fff80f3f3cc3fe33fbcfef0fbc3200f8c3e03f8ffe
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 1196313257
noncomputable def c1238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c83f200f703d30cbccc03040cc00c03f033303c1
noncomputable def c1238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccffefff80f333fbcfe30fbc3e03f83fe
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1238t⟩
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tl.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tr.values = true := by
  decide +kernel
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 2604161297
noncomputable def c1239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0400103070c103330cc00c00f0c3c0ccc
noncomputable def c1239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c0fec3f800ff0c803e3f0403230c8c3e
noncomputable def c1239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1239tl c1239tr
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1239t⟩
theorem c1239tl_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tl.values = true := by
  decide +kernel
theorem c1239tr_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tr.values = true := by
  decide +kernel
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1239tl c1239tr (by decide +kernel) c1239tl_closed c1239tr_closed
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 3884161297
noncomputable def c1240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c103330cc00c00f0c3c0ccc
noncomputable def c1240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f03fb0fe003c03e00c8c32f0c8c3e
noncomputable def c1240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1240tl c1240tr
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1240t⟩
theorem c1240tl_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tl.values = true := by
  decide +kernel
theorem c1240tr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tr.values = true := by
  decide +kernel
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1240tl c1240tr (by decide +kernel) c1240tl_closed c1240tr_closed
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 5292161297
noncomputable def c1241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf0400103070c103330cc00c00f0c3c0ccc
noncomputable def c1241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f0fe000c00f00f8c3e00c8c32f0c80fe
noncomputable def c1241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1241tl c1241tr
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1241t⟩
theorem c1241tl_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tl.values = true := by
  decide +kernel
theorem c1241tr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tr.values = true := by
  decide +kernel
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1241tl c1241tr (by decide +kernel) c1241tl_closed c1241tr_closed
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 5356161297
noncomputable def c1242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c103330cc00c00f0c3c0ccc
noncomputable def c1242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f0fe000c00f00f8c3e00c8c32f0c80fe
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1242t⟩
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tl.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tr.values = true := by
  decide +kernel
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 5612161297
noncomputable def c1243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c10f04001c0040c103330cc00c00f0c3c0ccc
noncomputable def c1243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03c0fec3f8003f0c803e3f0403230c8c3e
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1243t⟩
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tl.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tr.values = true := by
  decide +kernel
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 6188161297
noncomputable def c1244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c103330cc00c00f0c3c0ccc
noncomputable def c1244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc3f8033003cc3e30cbc3200f80fe
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1244t⟩
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tl.values = true := by
  decide +kernel
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tr.values = true := by
  decide +kernel
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 9004169297
noncomputable def c1245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10004c0103040cc00c00f033c0ccc
noncomputable def c1245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30f80fe003fc3200cb03230c803e
noncomputable def c1245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1245tl c1245tr
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1245t⟩
theorem c1245tl_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tl.values = true := by
  decide +kernel
theorem c1245tr_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tr.values = true := by
  decide +kernel
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1245tl c1245tr (by decide +kernel) c1245tl_closed c1245tr_closed
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 9004249297
noncomputable def c1246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10004c0103040cc00c00f033c0ccc
noncomputable def c1246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30f80fe003fc3200cb03230c803e
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1246t⟩
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tl.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tr.values = true := by
  decide +kernel
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 10284161297
noncomputable def c1247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00f30fbc3200f80fe00c80c10f040cc00c00f03330c32
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1247t⟩
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  decide +kernel
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 11692161297
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c1c0040c1c3070cc33330f000c00f00330001
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f000f003300cc3e03fbc3200c8c3200fb0fe
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 12076161297
noncomputable def c1249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cc03003c0fe00f8c3e000cc320f04032333003003c00cc0307c32
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1249t⟩
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  decide +kernel
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 12588161297
noncomputable def c1250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f30cc00f03f803e30f803330c80c10f040cc00c00f03333c32
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1250t⟩
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  decide +kernel
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 12716161297
noncomputable def c1251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c3e30cbc3203cbccc03040cc00c03f033303c1
noncomputable def c1251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03c03330cfc330ff8ffe03f8cfef3fbffe
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1251t⟩
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tl.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tr.values = true := by
  decide +kernel
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 14124177297
noncomputable def c1252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c100040c1c3040ccc3300f000c0c30c3c0ccc
noncomputable def c1252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f30f80fec3f8c32f0cb0cd00340cd00c803e
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1252t⟩
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tl.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tr.values = true := by
  decide +kernel
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 14124257297
noncomputable def c1253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0040c130f7cf000c0c3033c00cc
noncomputable def c1253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc0c8c3200f8ffd33f7cfd0ff7ffd
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1253t⟩
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tl.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tr.values = true := by
  decide +kernel
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 14124297297
noncomputable def c1254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1c330ccc00c0c3003300c1
noncomputable def c1254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f03fb0fe00fc03ec3f4c32f0c8c3e
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1254t⟩
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tl.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tr.values = true := by
  decide +kernel
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 14124305297
noncomputable def c1255tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xae343eb75713598007c24226a3eb713135c0fadd5c9e2e00006000000fad79000000000602f058000180262e00006000020007c24
noncomputable def c1255tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4c0003edd0001d6bc8071780003eadd5e0000fab75ab8003874d6b43eb7572b8b8003874c6ae000e1d00000003201
noncomputable def c1255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3413710134620) c1255tll c1255tlr
noncomputable def c1255trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x801f5b8ab8b807d6c2c6ae01f5b0b5ab807d6c24d660001238044807dab601120000e0ab348000382000800012380020fad4be
noncomputable def c1255trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x35ad007dbb74d7001f6edeb8d007dbb7c6b401f6edc04c0000b9f226a000e7db178000058fd5e0000163eb3c0000b9f
noncomputable def c1255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1329695545058) c1255trl c1255trr
noncomputable def c1255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2971043643101) c1255tl c1255tr
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xfa3eb40018000), (unpackWindows 16 3 5 0xd6b58d6ab8d26b8acf002635abe357ae2e44d5359eaf0c5e002240020000), c1255t⟩
theorem c1255tll_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255tll.values = true := by
  decide +kernel
theorem c1255tlr_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255tlr.values = true := by
  decide +kernel
theorem c1255tl_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3413710134620) c1255tll c1255tlr (by decide +kernel) c1255tll_closed c1255tlr_closed
theorem c1255trl_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255trl.values = true := by
  decide +kernel
theorem c1255trr_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255trr.values = true := by
  decide +kernel
theorem c1255tr_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1329695545058) c1255trl c1255trr (by decide +kernel) c1255trl_closed c1255trr_closed
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2971043643101) c1255tl c1255tr (by decide +kernel) c1255tl_closed c1255tr_closed
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 15404169297
noncomputable def c1256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff03230c803e30040c100c0cf003303cd
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1256t⟩
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256t.values = true := by
  decide +kernel
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 15404249297
noncomputable def c1257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f00f803fc0c83fdcff4c320304ccc30040cc00c0cf0c3330c1
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1257t⟩
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  decide +kernel
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 18092161297
noncomputable def c1258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf0700103070c103330cc00c00f0c3c0ccc
noncomputable def c1258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff0fe300c03f00f8c3e00c8c32f0c80fe
noncomputable def c1258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1258tl c1258tr
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1258t⟩
theorem c1258tl_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tl.values = true := by
  decide +kernel
theorem c1258tr_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tr.values = true := by
  decide +kernel
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1258tl c1258tr (by decide +kernel) c1258tl_closed c1258tr_closed
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 20524169297
noncomputable def c1259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f03f803f00f8c32f0c8c3e0f04ccc0304cf000c00f003303cd
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1259t⟩
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259t.values = true := by
  decide +kernel
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 20524249297
noncomputable def c1260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f03f803f00f8c32f0c8c3e0f04ccc0304cf000c00f003303fd
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1260t⟩
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  decide +kernel
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 23084161297
noncomputable def c1261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc8cf2f3cbc320f04c3203cbfcc0f30fcc33300300fc00ccf3300c1
noncomputable def c1261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03ffff803f03fc3fe33fbcfef0fbff200f8c3e03f8ffe
noncomputable def c1261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1261tl c1261tr
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1261t⟩
theorem c1261tl_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tl.values = true := by
  decide +kernel
theorem c1261tr_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tr.values = true := by
  decide +kernel
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1261tl c1261tr (by decide +kernel) c1261tl_closed c1261tr_closed
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 24748161297
noncomputable def c1262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8c323cc83cc00c033003300c1
noncomputable def c1262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3c300f833e030c03f
noncomputable def c1262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1262tl c1262tr
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1262t⟩
theorem c1262tl_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tl.values = true := by
  decide +kernel
theorem c1262tr_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tr.values = true := by
  decide +kernel
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1262tl c1262tr (by decide +kernel) c1262tl_closed c1262tr_closed
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 24876161297
noncomputable def c1263tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c130c8fccff300c13333ccc00c00f003303cc
noncomputable def c1263tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbff200f8c3e33cbcf20cc8f32fcc8ff2
noncomputable def c1263tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1263tll c1263tlr
noncomputable def c1263trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cffefff80c333fbcfe3cfbf3e03f83fe
noncomputable def c1263trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc0fc33f3f0ffc300ff33f
noncomputable def c1263tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c1263trl c1263trr
noncomputable def c1263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1263tl c1263tr
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1263t⟩
theorem c1263tll_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tll.values = true := by
  decide +kernel
theorem c1263tlr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tlr.values = true := by
  decide +kernel
theorem c1263tl_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1263tll c1263tlr (by decide +kernel) c1263tll_closed c1263tlr_closed
theorem c1263trl_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263trl.values = true := by
  decide +kernel
theorem c1263trr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263trr.values = true := by
  decide +kernel
theorem c1263tr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c1263trl c1263trr (by decide +kernel) c1263trl_closed c1263trr_closed
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1263tl c1263tr (by decide +kernel) c1263tl_closed c1263tr_closed
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 25388161297
noncomputable def c1264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f8c3ef0fbc320f04c3200fbfcc0f30fcc33300300fc00ccf3300c1
noncomputable def c1264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03fffcc03f03fc3f333cfcf3fffbcfe0ff8ffe03ccff3
noncomputable def c1264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1264tl c1264tr
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1264t⟩
theorem c1264tl_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tl.values = true := by
  decide +kernel
theorem c1264tr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tr.values = true := by
  decide +kernel
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1264tl c1264tr (by decide +kernel) c1264tl_closed c1264tr_closed
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 25516161297
noncomputable def c1265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c3e30cbc320fcbccc03040cc00c03f033303c1
noncomputable def c1265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fc0f333cfcf30ff8ffe03f8cfef3fbffe
noncomputable def c1265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1265tl c1265tr
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1265t⟩
theorem c1265tl_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tl.values = true := by
  decide +kernel
theorem c1265tr_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tr.values = true := by
  decide +kernel
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1265tl c1265tr (by decide +kernel) c1265tl_closed c1265tr_closed
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 44161337
noncomputable def c1266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0cf8f3233c8ff20f300c100c03300330c32
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1266t⟩
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  decide +kernel
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 108193357
noncomputable def c1267tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc330f0ccc0333000c0033030cc30fc003f0c0fc300f0000c000f0303c0000c
noncomputable def c1267tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f070fc10cf0703c130f0733c1c0304c301003040301c0004c001c0c0403c1
noncomputable def c1267tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c1267tll c1267tlr
noncomputable def c1267trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cb00f23c0cb00320c0cbf032ccc34c30d0cc34030d0ff073fc1c0c340032
noncomputable def c1267trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc030cc0c330ff803fec0ff800c30c3fb00fe303f8f03e0c0fb303e003fb30fe
noncomputable def c1267tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1267trl c1267trr
noncomputable def c1267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53185) c1267tl c1267tr
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1267t⟩
theorem c1267tll_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tll.values = true := by
  decide +kernel
theorem c1267tlr_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tlr.values = true := by
  decide +kernel
theorem c1267tl_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c1267tll c1267tlr (by decide +kernel) c1267tll_closed c1267tlr_closed
theorem c1267trl_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267trl.values = true := by
  decide +kernel
theorem c1267trr_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267trr.values = true := by
  decide +kernel
theorem c1267tr_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1267trl c1267trr (by decide +kernel) c1267trl_closed c1267trr_closed
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53185) c1267tl c1267tr (by decide +kernel) c1267tl_closed c1267tr_closed
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 172193357
noncomputable def c1268tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x100c0730ccc033030cc3c33303f030fc300f0000c000f000fc000cc
noncomputable def c1268tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff04000dc3f04cfc10ff0703c130f0700c130c0400c100f040fc1
noncomputable def c1268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197377) c1268tll c1268tlr
noncomputable def c1268trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c8003e3c0cbf032003cb330d000c8c30d00c37030d0cc343032
noncomputable def c1268trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc030cc0c330ff800030030f30fe00ffb00fe3c0f800fe0c3fb03fe
noncomputable def c1268tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1268trl c1268trr
noncomputable def c1268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c1268tl c1268tr
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1268t⟩
theorem c1268tll_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268tll.values = true := by
  decide +kernel
theorem c1268tlr_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268tlr.values = true := by
  decide +kernel
theorem c1268tl_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197377) c1268tll c1268tlr (by decide +kernel) c1268tll_closed c1268tlr_closed
theorem c1268trl_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268trl.values = true := by
  decide +kernel
theorem c1268trr_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268trr.values = true := by
  decide +kernel
theorem c1268tr_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1268trl c1268trr (by decide +kernel) c1268trl_closed c1268trr_closed
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c1268tl c1268tr (by decide +kernel) c1268tl_closed c1268tr_closed
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 236193357
noncomputable def c1269tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff070fc133f0700c130c0400c103f040301c0330f0cc30fc0003000fc303f0003330301
noncomputable def c1269tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0c3c0ff8c3fecc3f8f03e0c3f803fe000f800f2c03c830320cc37330dfc0cb003e
noncomputable def c1269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c1269tl c1269tr
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1269t⟩
theorem c1269tl_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269tl.values = true := by
  decide +kernel
theorem c1269tr_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269tr.values = true := by
  decide +kernel
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c1269tl c1269tr (by decide +kernel) c1269tl_closed c1269tr_closed
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 556193357
noncomputable def c1270tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc043cc3f33fcc0330ccc00c00f00fc3ccc
noncomputable def c1270tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c83323ccbf32fc34c320f0430d3c37c32
noncomputable def c1270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1270tll c1270tlr
noncomputable def c1270trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfbc3e0cf8f3effc803ef3c83f23fc8c3e
noncomputable def c1270trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3030f0c30f0cffe33fbcfe0ffbffe
noncomputable def c1270tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1270trl c1270trr
noncomputable def c1270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1270tl c1270tr
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1270t⟩
theorem c1270tll_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tll.values = true := by
  decide +kernel
theorem c1270tlr_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tlr.values = true := by
  decide +kernel
theorem c1270tl_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1270tll c1270tlr (by decide +kernel) c1270tll_closed c1270tlr_closed
theorem c1270trl_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270trl.values = true := by
  decide +kernel
theorem c1270trr_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270trr.values = true := by
  decide +kernel
theorem c1270tr_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1270trl c1270trr (by decide +kernel) c1270trl_closed c1270trr_closed
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1270tl c1270tr (by decide +kernel) c1270tl_closed c1270tr_closed
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 876193357
noncomputable def c1271tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0430cccc330f0cc30fc000cc000c003f0c0fc300cc
noncomputable def c1271tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30d33f043fc1cff040fc130c0400c1c03070fc1
noncomputable def c1271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197377) c1271tll c1271tlr
noncomputable def c1271trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f800f2c03c8003e0c0c8f03230c34330dccc37f032
noncomputable def c1271trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f330ff800f3c03cc03fe3c0f830fecc3fb03fe
noncomputable def c1271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208958) c1271trl c1271trr
noncomputable def c1271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c1271tl c1271tr
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1271t⟩
theorem c1271tll_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tll.values = true := by
  decide +kernel
theorem c1271tlr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tlr.values = true := by
  decide +kernel
theorem c1271tl_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197377) c1271tll c1271tlr (by decide +kernel) c1271tll_closed c1271tlr_closed
theorem c1271trl_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271trl.values = true := by
  decide +kernel
theorem c1271trr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271trr.values = true := by
  decide +kernel
theorem c1271tr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208958) c1271trl c1271trr (by decide +kernel) c1271trl_closed c1271trr_closed
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c1271tl c1271tr (by decide +kernel) c1271tl_closed c1271tr_closed
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 1132193357
noncomputable def c1272tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c04c301cc330f0cc00c0400ccc033303f0000c003f030fc030cc
noncomputable def c1272tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc1cff040fc1c3f04cfc130f0433c1c030403c1c0f0733c1
noncomputable def c1272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1272tll c1272tlr
noncomputable def c1272trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fb303e003cb00f2000f830323c0c8330dc0c34c30dccc37f032
noncomputable def c1272trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f3303cf03fe30ff800f30c3fb30fe003fb00fe303f803fe
noncomputable def c1272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1272trl c1272trr
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1272t⟩
theorem c1272tll_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tll.values = true := by
  decide +kernel
theorem c1272tlr_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tlr.values = true := by
  decide +kernel
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1272tll c1272tlr (by decide +kernel) c1272tll_closed c1272tlr_closed
theorem c1272trl_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272trl.values = true := by
  decide +kernel
theorem c1272trr_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272trr.values = true := by
  decide +kernel
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1272trl c1272trr (by decide +kernel) c1272trl_closed c1272trr_closed
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 1196193357
noncomputable def c1273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cbf0d30c830d03043c13c37fcc0f30fcc33300300fc00ccf330301
noncomputable def c1273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf0f30fcfffe0ff8ffe03cccfef0f80fe00f83f23fcbff230fbcfe
noncomputable def c1273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1273tl c1273tr
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1273t⟩
theorem c1273tl_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tl.values = true := by
  decide +kernel
theorem c1273tr_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tr.values = true := by
  decide +kernel
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1273tl c1273tr (by decide +kernel) c1273tl_closed c1273tr_closed
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 2604233357
noncomputable def c1274t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c30fe00ff8003efc0c800f23c0f8330d003040fc13c330003000fc000cc00c043032
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 3 3 2 0xf0c0), c1274t⟩
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274t.values = true := by
  decide +kernel
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 7724233357
noncomputable def c1275tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x899c691a4c00016dadae08998007a4c22667a4693000252dba240000000060000052d86900008001e89000000eb6b8
noncomputable def c1275tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1120000e0804480f4b4d011348d2d3400000f4711000075b48040006d6d20100016c348040005b74711
noncomputable def c1275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1275tll c1275tlr
noncomputable def c1275trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1c001d7480025b6b4b600094b612d8044d2db9ae00080001238899800099e0112001e6b800200eb4b6
noncomputable def c1275trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x91a5b09c899c6969ee00087a5b09c044c696de24ce603d2369339d2348da01127a5b7888999e969ee
noncomputable def c1275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1965929938) c1275trl c1275trr
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1321105097602) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa5b74b6234b1e96a46803d23489e91b6d603ac0038000), (unpackWindows 4 3 5 0x226602240020000), c1275t⟩
theorem c1275tll_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275tll.values = true := by
  decide +kernel
theorem c1275tlr_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275tlr.values = true := by
  decide +kernel
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1275tll c1275tlr (by decide +kernel) c1275tll_closed c1275tlr_closed
theorem c1275trl_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275trl.values = true := by
  decide +kernel
theorem c1275trr_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275trr.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1965929938) c1275trl c1275trr (by decide +kernel) c1275trl_closed c1275trr_closed
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1321105097602) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 16684233357
noncomputable def c1276tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8ba475908999d6ba4c2266b5ae9300021e91d64000148adae08998007a4c000000006000020007a24000003adae089980eba4c
noncomputable def c1276tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x80001238044ad74b4d01120000e093398000382000148e9c4404480f4b4d000075b4804000456d201000003d1c440449d74b4d
noncomputable def c1276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1276tll c1276tlr
noncomputable def c1276trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4ce6001d7488999d749c62266b5d271800700075d2000803ad2d8002522b4b60112001e6b80449e919ae0112ba466b889980f49c6
noncomputable def c1276trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22e96ca7001c7a457a80072e915ea00087a5b29c04c9d748da4ce675ad749339ad6b5d2013203d236804cad748da
noncomputable def c1276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1321106060754) c1276trl c1276trr
noncomputable def c1276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590960658846) c1276tl c1276tr
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb5d0eba00f45d227a46915ad6b3ad603ac0038000), (unpackWindows 4 3 5 0x226602240020000), c1276t⟩
theorem c1276tll_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tll.values = true := by
  decide +kernel
theorem c1276tlr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tlr.values = true := by
  decide +kernel
theorem c1276tl_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1276tll c1276tlr (by decide +kernel) c1276tll_closed c1276tlr_closed
theorem c1276trl_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276trl.values = true := by
  decide +kernel
theorem c1276trr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276trr.values = true := by
  decide +kernel
theorem c1276tr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1321106060754) c1276trl c1276trr (by decide +kernel) c1276trl_closed c1276trr_closed
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590960658846) c1276tl c1276tr (by decide +kernel) c1276tl_closed c1276tr_closed
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 21804233357
noncomputable def c1277tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x72e91a6c0000000c8048999d6ba4c2266b5ae9300071e91a6c000148adae08998007a4c000000006000020007a24000003adae089980eba4c
noncomputable def c1277tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x80001238044ad74b4d01120000e093398000382000148d1ce404480f4b4d000115b480400000f471100014b65c440449d74b4d
noncomputable def c1277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 30855681) c1277tll c1277tlr
noncomputable def c1277trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x133980075d24ce603ad7488999d749c62266b5d271800700075d2000803ad2d8002522b4b60112001e6b80449e919ae0112ba466b889980f49c6
noncomputable def c1277trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8ba5b29c0071e96de6001cba5b7980021e96ca703b603d23680ed9d748da4ce6b5ad7480071e915d2001cba457480edad748da
noncomputable def c1277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1321135945170) c1277trl c1277trr
noncomputable def c1277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590960658846) c1277tl c1277tr
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x2e963d2cb5d0eba00f45d227a46915ad6b3ad603ac0038000), (unpackWindows 5 3 5 0x1133001c02240020000), c1277t⟩
theorem c1277tll_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tll.values = true := by
  decide +kernel
theorem c1277tlr_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tlr.values = true := by
  decide +kernel
theorem c1277tl_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 30855681) c1277tll c1277tlr (by decide +kernel) c1277tll_closed c1277tlr_closed
theorem c1277trl_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277trl.values = true := by
  decide +kernel
theorem c1277trr_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277trr.values = true := by
  decide +kernel
theorem c1277tr_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1321135945170) c1277trl c1277trr (by decide +kernel) c1277trl_closed c1277trr_closed
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590960658846) c1277tl c1277tr (by decide +kernel) c1277tl_closed c1277tr_closed
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 23084233357
noncomputable def c1278tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x11369db1540448000382000003d9c440006e23201000075b480404480f6c55226b3b4edd089a8007b54226a7b4edd00020007b24000000006000006371180000003adae00000003201
noncomputable def c1278tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x87b6369c0024ed8da7226a7b63bb935e80f69e24d7b69da78889aced8eee01136c6eb180448007aae000803ad2d80005b1b89200080001238002637148e226a0002a7800700075da
noncomputable def c1278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1329963467650) c1278tl c1278tr
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x16c6e76c1ed8b4ec03da7699ed3c6e203ac0038000), (unpackWindows 4 3 5 0x226a02240020000), c1278t⟩
theorem c1278tl_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tl.values = true := by
  decide +kernel
theorem c1278tr_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tr.values = true := by
  decide +kernel
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1329963467650) c1278tl c1278tr (by decide +kernel) c1278tl_closed c1278tr_closed
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 172273357
noncomputable def c1279tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0010c33330cc3c33003f0000c0c0f0f03c000cc
noncomputable def c1279tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33d300f7c03d00cf4f3c10030433c1ccf040fc1
noncomputable def c1279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c1279tll c1279tlr
noncomputable def c1279trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303efc0c800f2000f830320ccf7333dc00c8f032
noncomputable def c1279trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c30c30c3cc30c03fe303fbc0fe0c3fb3003
noncomputable def c1279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1279trl c1279trr
noncomputable def c1279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246589) c1279tl c1279tr
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1279t⟩
theorem c1279tll_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279tll.values = true := by
  decide +kernel
theorem c1279tlr_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279tlr.values = true := by
  decide +kernel
theorem c1279tl_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c1279tll c1279tlr (by decide +kernel) c1279tll_closed c1279tlr_closed
theorem c1279trl_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279trl.values = true := by
  decide +kernel
theorem c1279trr_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279trr.values = true := by
  decide +kernel
theorem c1279tr_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1279trl c1279trr (by decide +kernel) c1279trl_closed c1279trr_closed
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246589) c1279tl c1279tr (by decide +kernel) c1279tl_closed c1279tr_closed
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 428273357
noncomputable def c1280tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30fcc3333f0c0333ccc0c30c0cf0303f000c00f00030f0c
noncomputable def c1280tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0cbf3d0cf4f3d00c803d30f40c100043010f07c3d
noncomputable def c1280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1280tll c1280tlr
noncomputable def c1280trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfbf3ef0f803e30f833e3fcbcf20fc80f23ccbf3233cbff2
noncomputable def c1280trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0ccc33c0ff03f30fffe300c3fe33fbcfe3ffbc03
noncomputable def c1280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1280trl c1280trr
noncomputable def c1280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1280tl c1280tr
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1280t⟩
theorem c1280tll_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tll.values = true := by
  decide +kernel
theorem c1280tlr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tlr.values = true := by
  decide +kernel
theorem c1280tl_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1280tll c1280tlr (by decide +kernel) c1280tll_closed c1280tlr_closed
theorem c1280trl_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280trl.values = true := by
  decide +kernel
theorem c1280trr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280trr.values = true := by
  decide +kernel
theorem c1280tr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1280trl c1280trr (by decide +kernel) c1280trl_closed c1280trr_closed
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1280tl c1280tr (by decide +kernel) c1280tl_closed c1280tr_closed
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 492273357
noncomputable def c1281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c80f2fcf433d3cf4c320307ccc0c040cc00c03f033303c1
noncomputable def c1281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0ccc33ffbffef30ccfef3fbc3e00f8c3e03f83fe
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1281t⟩
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tl.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tr.values = true := by
  decide +kernel
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 556273357
noncomputable def c1282tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3010f30fccff30ccc00c03f00333ccc
noncomputable def c1282tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2f0c80f233cbf3d0f0433d3cf4c32
noncomputable def c1282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1282tll c1282tlr
noncomputable def c1282trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe0cf8f3efcf8c3e3fcbff200fbc3e
noncomputable def c1282trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc33f0fffef3f83fe3ff8cc3
noncomputable def c1282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1282trl c1282trr
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1282t⟩
theorem c1282tll_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tll.values = true := by
  decide +kernel
theorem c1282tlr_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tlr.values = true := by
  decide +kernel
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1282tll c1282tlr (by decide +kernel) c1282tll_closed c1282tlr_closed
theorem c1282trl_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282trl.values = true := by
  decide +kernel
theorem c1282trr_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282trr.values = true := by
  decide +kernel
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1282trl c1282trr (by decide +kernel) c1282trl_closed c1282trr_closed
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 876273357
noncomputable def c1283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c80f2fcf433d3cf4c320307ccc0c040cc00c03f033303c1
noncomputable def c1283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcccf33ffbffef3cccfef3fbc3e00f8c3e03f83fe
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1283t⟩
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tl.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tr.values = true := by
  decide +kernel
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 1068273357
noncomputable def c1284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc323cf7f3d0f04301030433d3f33ccc0f300cc00c03f03333fcc
noncomputable def c1284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff3fff83fe3ff8cf333fbc3e03f803e03c83f230fbcfe
noncomputable def c1284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1284tl c1284tr
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1284t⟩
theorem c1284tl_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tl.values = true := by
  decide +kernel
theorem c1284tr_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tr.values = true := by
  decide +kernel
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1284tl c1284tr (by decide +kernel) c1284tl_closed c1284tr_closed
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 1196273357
noncomputable def c1285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c80f2fcf433d3cf4c320307ccc0c040cc00c03f033303c1
noncomputable def c1285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcccf33ffbffef3cccfef3fbc3e00f8c3e03f83fe
noncomputable def c1285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1285tl c1285tr
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1285t⟩
theorem c1285tl_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tl.values = true := by
  decide +kernel
theorem c1285tr_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tr.values = true := by
  decide +kernel
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1285tl c1285tr (by decide +kernel) c1285tl_closed c1285tr_closed
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 9004313357
noncomputable def c1286tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3201226675ae910899ad6ba442266001e93000052fb6b8000000006000020007a24000003adae089980eba44
noncomputable def c1286tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4ce60000e08044ad74bcd01120000e0804480f4bcd00017db480400000f471100014be1c440449d74bcd
noncomputable def c1286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 30855681) c1286tll c1286tlr
noncomputable def c1286trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1338ad6b5d24ce2001d74933880eb5d24ce275ad74800252fb4b62266000267804480079ae000803ad2d800700075d2
noncomputable def c1286trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8ba5f09c044ae979ee00087a5f09c0072e97de2226675d2378899ad748de001c7a5f7880449e979ee
noncomputable def c1286tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590961658078) c1286trl c1286trr
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872078) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x14bed74b9e975ae875d007a2d6b3ad603ac0038000), (unpackWindows 4 3 5 0x226602240020000), c1286t⟩
theorem c1286tll_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tll.values = true := by
  decide +kernel
theorem c1286tlr_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tlr.values = true := by
  decide +kernel
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 30855681) c1286tll c1286tlr (by decide +kernel) c1286tll_closed c1286tlr_closed
theorem c1286trl_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286trl.values = true := by
  decide +kernel
theorem c1286trr_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286trr.values = true := by
  decide +kernel
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590961658078) c1286trl c1286trr (by decide +kernel) c1286trl_closed c1286trr_closed
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872078) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 15404313357
noncomputable def c1287t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc30fe00ff8003efc0c800f23c0f8333d003040fc13c330003000fc000cc00c043032
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 3 3 2 0xf0c0), c1287t⟩
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 2) c1287t.values = true := by
  decide +kernel
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 20524313357
noncomputable def c1288tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2266001e93089d9d6ba442276b5ae91000000eb6b80000000060000052f96900008001e89089d80eba44
noncomputable def c1288tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4ce60000e08044ad74bed01120000e0804480f4bcd000075b48040005f2d201000003d1c440449d74bed
noncomputable def c1288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1288tll c1288tlr
noncomputable def c1288tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8ba5f29c044ae97de600087a5f29c89dad748de227603d237889d9d748de01127a5f7993b89d6b5d24ee2001d7493b880eb5d200094be52d8899800099e0112001e6b800200eb4b6001c001d7493b8ad6b5d2
noncomputable def c1288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872078) c1288tl c1288tr
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x14be574b9e975ae875d007a2d6b3ad603ac0038000), (unpackWindows 5 3 5 0x113b226602240020000), c1288t⟩
theorem c1288tll_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tll.values = true := by
  decide +kernel
theorem c1288tlr_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tlr.values = true := by
  decide +kernel
theorem c1288tl_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1288tll c1288tlr (by decide +kernel) c1288tll_closed c1288tlr_closed
theorem c1288tr_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tr.values = true := by
  decide +kernel
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872078) c1288tl c1288tr (by decide +kernel) c1288tl_closed c1288tr_closed
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 23084313357
noncomputable def c1289tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc103f07ffccfcf30ffcc00c04f0ccfc3300ff0000c003f000330f3cc
noncomputable def c1289tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3c803f2003cbf0f2033cbff3d0c0c83f3d3ccf7f33d3fcf7f032
noncomputable def c1289tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c1289tll c1289tlr
noncomputable def c1289trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfe3f3f8f0feffcf830fefc3f8f33efccf8f03efffc8003efc0f8ff3e
noncomputable def c1289trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3fffcffffff80cff0f3fc0ffe0fff8f3fe00ff833fefcff8fffe
noncomputable def c1289tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261374) c1289trl c1289trr
noncomputable def c1289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c1289tl c1289tr
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c1289t⟩
theorem c1289tll_closed : every (GhostNGram.checkLocal c1289M c1289S 2) c1289tll.values = true := by
  decide +kernel
theorem c1289tlr_closed : every (GhostNGram.checkLocal c1289M c1289S 2) c1289tlr.values = true := by
  decide +kernel
theorem c1289tl_closed : every (GhostNGram.checkLocal c1289M c1289S 2) c1289tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c1289tll c1289tlr (by decide +kernel) c1289tll_closed c1289tlr_closed
theorem c1289trl_closed : every (GhostNGram.checkLocal c1289M c1289S 2) c1289trl.values = true := by
  decide +kernel
theorem c1289trr_closed : every (GhostNGram.checkLocal c1289M c1289S 2) c1289trr.values = true := by
  decide +kernel
theorem c1289tr_closed : every (GhostNGram.checkLocal c1289M c1289S 2) c1289tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261374) c1289trl c1289trr (by decide +kernel) c1289trl_closed c1289trr_closed
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 2) c1289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c1289tl c1289tr (by decide +kernel) c1289tl_closed c1289tr_closed
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 44161377
noncomputable def c1290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f320cc8f3230c80c10f07c323f33ccc0f300cc00c00f03333fcc
noncomputable def c1290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffe0ff8ffe33fbf3e03fbcfe0cf8c3ef0fbff2f3c8ff200f8f3e
noncomputable def c1290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1290tl c1290tr
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1290t⟩
theorem c1290tl_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tl.values = true := by
  decide +kernel
theorem c1290tr_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tr.values = true := by
  decide +kernel
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1290tl c1290tr (by decide +kernel) c1290tl_closed c1290tr_closed
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 2668161397
noncomputable def c1291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030c3cc3ef0c803e03f80c10f040cc00c00f03330c32
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1291t⟩
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  decide +kernel
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part119
