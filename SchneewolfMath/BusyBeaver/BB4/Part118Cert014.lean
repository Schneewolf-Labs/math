import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c1191M : Machine 4 := unpackMachine4 1064705437
noncomputable def c1191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc33eccf803e3337032c0fb0c130040c103f0030f0c0c3cc3f0cc1
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1191t⟩
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191t.values = true := by
  decide +kernel
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 1064769437
noncomputable def c1192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0cfcf3f03fcf0f00fc00c3c3030f30fc
noncomputable def c1192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33f3f703200fb0c1fff0c010304cfd
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1192t⟩
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tl.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tr.values = true := by
  decide +kernel
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 1064777437
noncomputable def c1193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f04c3dc3043c1cf070fc3004c3c00c3c3003f00c1
noncomputable def c1193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8c3303fb0fe0ff8ffdc0c83fdc3f4cfdcff403e
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1193t⟩
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tl.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tr.values = true := by
  decide +kernel
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 1064785437
noncomputable def c1194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c3300f8cfdc0c83fe03070fc3004c3c00c3c3003f30c1
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1194t⟩
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  decide +kernel
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 1064777457
noncomputable def c1195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f04c0100c00fcc3f00c1
noncomputable def c1195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fec3fb03230f40fdc3f403e
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1195t⟩
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tl.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tr.values = true := by
  decide +kernel
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 1064649537
noncomputable def c1196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc103070c1cff30fc0ff0c01c0f33f03fc0cf000c30300fc00fc
noncomputable def c1196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330ffb3fe03f803ec0fb0fe3f343cdcf34c0dcf04fc13337032
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1196t⟩
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tl.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tr.values = true := by
  decide +kernel
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 1064657537
noncomputable def c1197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xdcf04fc1c304c0103043c100040fcc3f33f000c03f03fc3001
noncomputable def c1197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330ffb3fe03fb03200fb0fe3f343cdcf370cd30340cd3334032
noncomputable def c1197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1197tl c1197tr
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1197t⟩
theorem c1197tl_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tl.values = true := by
  decide +kernel
theorem c1197tr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tr.values = true := by
  decide +kernel
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1197tl c1197tr (by decide +kernel) c1197tl_closed c1197tr_closed
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 1064665537
noncomputable def c1198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc103070c10f040fcc3f33f000c03f03fc0c01
noncomputable def c1198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8c3303fb0fe0ffb03200fb3cd33343cd3f3703e
noncomputable def c1198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1198tl c1198tr
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1198t⟩
theorem c1198tl_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tl.values = true := by
  decide +kernel
theorem c1198tr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tr.values = true := by
  decide +kernel
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1198tl c1198tr (by decide +kernel) c1198tl_closed c1198tr_closed
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 1064689537
noncomputable def c1199tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xfb3c804002266fb2d01160000804045a5957c00116c655f00000000320122e09632ab08b2000999c22e004b2ab00004df6790000000006000458133790000157d9e408b8318caac
noncomputable def c1199tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x957d96f9643800048322e0c6556f88b801335be22e096556f80024df65be22c80000e08045a66f8590116cabe165705a58c6555c160025935705812c6555c16c631954002000058e
noncomputable def c1199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590019373) c1199tl c1199tr
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xabed37d98caa5950266cabd337b18c4b1804b00048000), (unpackWindows 5 3 5 0x1170011645900020000), c1199t⟩
theorem c1199tl_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tl.values = true := by
  decide +kernel
theorem c1199tr_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tr.values = true := by
  decide +kernel
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590019373) c1199tl c1199tr (by decide +kernel) c1199tl_closed c1199tr_closed
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 1064705537
noncomputable def c1200tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcc3f03fccff0ff000c03f0cfc00fc
noncomputable def c1200tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd3f04c0d33343c103070c133073c1
noncomputable def c1200tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1200tll c1200tlr
noncomputable def c1200trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333e00fb03e0cfb3323f370320cc8f32
noncomputable def c1200trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fccc33c3f83fecff8cf3
noncomputable def c1200tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1200trl c1200trr
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1200t⟩
theorem c1200tll_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tll.values = true := by
  decide +kernel
theorem c1200tlr_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tlr.values = true := by
  decide +kernel
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1200tll c1200tlr (by decide +kernel) c1200tll_closed c1200tlr_closed
theorem c1200trl_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200trl.values = true := by
  decide +kernel
theorem c1200trr_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200trr.values = true := by
  decide +kernel
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1200trl c1200trr (by decide +kernel) c1200trl_closed c1200trr_closed
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 1064729537
noncomputable def c1201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x307ffc30073fcf3f03fc3ff30fcf0f00fccfc0030f0c03f03fc0cfc
noncomputable def c1201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330ffb3fe03fb03200fb0fecff4cfd0ff4fc10f073c130f4ffd
noncomputable def c1201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1201tl c1201tr
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1201t⟩
theorem c1201tl_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tl.values = true := by
  decide +kernel
theorem c1201tr_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tr.values = true := by
  decide +kernel
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1201tl c1201tr (by decide +kernel) c1201tl_closed c1201tr_closed
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 1064737537
noncomputable def c1202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc1cf04fc1c307c0103043c1c3f3ff003f33f000c03f03fc0c01
noncomputable def c1202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c33c3f803e03f83fefff73fd3ff7cfdf0f4cfd0ff7032
noncomputable def c1202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1202tl c1202tr
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1202t⟩
theorem c1202tl_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tl.values = true := by
  decide +kernel
theorem c1202tr_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tr.values = true := by
  decide +kernel
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1202tl c1202tr (by decide +kernel) c1202tl_closed c1202tr_closed
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 1064745537
noncomputable def c1203tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30fc33f3cfc3fc3ff000c03f0cfc00fc
noncomputable def c1203tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc1f0040c13ff3ffc30070c1
noncomputable def c1203tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1203tll c1203tlr
noncomputable def c1203trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfbffdc0cbc320ff73fdf0f4cfdf3f4ffd
noncomputable def c1203trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccffefff8c33f3f83fe03fb0fe33fb3fe
noncomputable def c1203tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1203trl c1203trr
noncomputable def c1203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1203tl c1203tr
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1203t⟩
theorem c1203tll_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tll.values = true := by
  decide +kernel
theorem c1203tlr_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tlr.values = true := by
  decide +kernel
theorem c1203tl_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1203tll c1203tlr (by decide +kernel) c1203tll_closed c1203tlr_closed
theorem c1203trl_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203trl.values = true := by
  decide +kernel
theorem c1203trr_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203trr.values = true := by
  decide +kernel
theorem c1203tr_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1203trl c1203trr (by decide +kernel) c1203trl_closed c1203trr_closed
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1203tl c1203tr (by decide +kernel) c1203tl_closed c1203tr_closed
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 1064769537
noncomputable def c1204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c1cf040c1cff0c01c3040fcc3f33f000c03f03fc03fc
noncomputable def c1204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8c3303fb0fe0ff8ffdc0c83fd30f4cfdcff403e
noncomputable def c1204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1204tl c1204tr
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1204t⟩
theorem c1204tl_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tl.values = true := by
  decide +kernel
theorem c1204tr_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tr.values = true := by
  decide +kernel
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1204tl c1204tr (by decide +kernel) c1204tl_closed c1204tr_closed
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 1064777537
noncomputable def c1205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc130f43c103070c1cf040fcc3f33f000c03f03fc0c01
noncomputable def c1205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8c3303fb0fe0ff8ffdc0c83fdc3f4cfdcff403e
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1205t⟩
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tl.values = true := by
  decide +kernel
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tr.values = true := by
  decide +kernel
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 1064649557
noncomputable def c1206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103070c133070fc00c303003f0c01
noncomputable def c1206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fec3f803e3f04c0dc0cb03e
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1206t⟩
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tl.values = true := by
  decide +kernel
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tr.values = true := by
  decide +kernel
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 1064657557
noncomputable def c1207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c30700100c00fcc3f0c01
noncomputable def c1207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fec3fb0323f04c0d00c803e
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1207t⟩
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tl.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tr.values = true := by
  decide +kernel
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 1064665557
noncomputable def c1208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3303fb0fec0c8fc1303403e0f040c1c3070fc00c00fc30073c1
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1208t⟩
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208t.values = true := by
  decide +kernel
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 1064689557
noncomputable def c1209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc130040c1c3040fc00c003cc0f30fc
noncomputable def c1209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c0f80fec3fb032cf04fc1303403e
noncomputable def c1209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1209tl c1209tr
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1209t⟩
theorem c1209tl_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tl.values = true := by
  decide +kernel
theorem c1209tr_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tr.values = true := by
  decide +kernel
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1209tl c1209tr (by decide +kernel) c1209tl_closed c1209tr_closed
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 1064697557
noncomputable def c1210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c1000700100c00fcc3f0c01
noncomputable def c1210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300f80fec3f8032003700d3037032
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1210t⟩
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tl.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tr.values = true := by
  decide +kernel
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 1064705557
noncomputable def c1211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0fec3f803e3037032c0fb3c1c3043c1300403003f30fc0304fc1
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1211t⟩
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  decide +kernel
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 1064729557
noncomputable def c1212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c130040c1c3040fc00c3c30f0f30fc
noncomputable def c1212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fec3fb0323f04c3d33f403e
noncomputable def c1212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1212tl c1212tr
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1212t⟩
theorem c1212tl_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tl.values = true := by
  decide +kernel
theorem c1212tr_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tr.values = true := by
  decide +kernel
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1212tl c1212tr (by decide +kernel) c1212tl_closed c1212tr_closed
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 1064737557
noncomputable def c1213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c304c0100c00fcc3f3c01
noncomputable def c1213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fec3fb0323f07fc130f403e
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1213t⟩
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tl.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tr.values = true := by
  decide +kernel
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 1064745557
noncomputable def c1214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc130f73c1c3043c13f07cfc30070fc00c00fc33f00c1
noncomputable def c1214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cccfe03fb0fef3fb032f0c8ffd0ff73fdfff403e
noncomputable def c1214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1214tl c1214tr
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1214t⟩
theorem c1214tl_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tl.values = true := by
  decide +kernel
theorem c1214tr_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tr.values = true := by
  decide +kernel
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1214tl c1214tr (by decide +kernel) c1214tl_closed c1214tr_closed
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 1064769557
noncomputable def c1215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3303fb0fec0c8fc130f403e0f040c1c3070fc00c00fc30073c1
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1215t⟩
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215t.values = true := by
  decide +kernel
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 1064777557
noncomputable def c1216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f04c0100c00fcc3f00c1
noncomputable def c1216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fec3fb03230f40fdc3f403e
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1216t⟩
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tl.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tr.values = true := by
  decide +kernel
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 1064785557
noncomputable def c1217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3303fb0fec0c8fc130f403e0f040c1c3070fc00c00fc30073c1
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1217t⟩
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  decide +kernel
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 2344641577
noncomputable def c1218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc1c0c80c1c304cc103f30fc00c3030c0f0c01
noncomputable def c1218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f03e30cfc0f3fcbff2f3c83f2cfc803e
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1218t⟩
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tl.values = true := by
  decide +kernel
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tr.values = true := by
  decide +kernel
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 4904641577
noncomputable def c1219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc33333c03e3fcbff2c0f83f2c307032300403003f30fc03073f2
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1219t⟩
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  decide +kernel
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 11304641577
noncomputable def c1220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc8cc1f30703230040c100c00fcc3f30c1
noncomputable def c1220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ff3e30ccccf0cfb33effc803ec0f8f3e
noncomputable def c1220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1220tl c1220tr
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1220t⟩
theorem c1220tl_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tl.values = true := by
  decide +kernel
theorem c1220tr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tr.values = true := by
  decide +kernel
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1220tl c1220tr (by decide +kernel) c1220tl_closed c1220tr_closed
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 17704641577
noncomputable def c1221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80c1c304c0100c00fcc3f3c01
noncomputable def c1221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3333fc03ecfc8ff2ffcbc3e
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1221t⟩
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tl.values = true := by
  decide +kernel
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tr.values = true := by
  decide +kernel
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 1064649597
noncomputable def c1222tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f303c03f33f000c30300fc0ff0
noncomputable def c1222tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf070c1cff0c010304cc1
noncomputable def c1222tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1222tll c1222tlr
noncomputable def c1222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfccc330ffb3fe33cc0fe00fb03e3f34ccd0f373cdc0cb0fe
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1222t⟩
theorem c1222tll_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tll.values = true := by
  decide +kernel
theorem c1222tlr_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tlr.values = true := by
  decide +kernel
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1222tll c1222tlr (by decide +kernel) c1222tll_closed c1222tlr_closed
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tr.values = true := by
  decide +kernel
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 1064657597
noncomputable def c1223tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x1c3f03fccff0ff000c03f0cfc00fc
noncomputable def c1223tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc034fc100343c130040c1c3073c1
noncomputable def c1223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c1223tll c1223tlr
noncomputable def c1223trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8fcd00c83cd03370cd33373cd
noncomputable def c1223trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf3fe03fb0fe0ff8c33
noncomputable def c1223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1223trl c1223trr
noncomputable def c1223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1223tl c1223tr
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1223t⟩
theorem c1223tll_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tll.values = true := by
  decide +kernel
theorem c1223tlr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tlr.values = true := by
  decide +kernel
theorem c1223tl_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c1223tll c1223tlr (by decide +kernel) c1223tll_closed c1223tlr_closed
theorem c1223trl_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223trl.values = true := by
  decide +kernel
theorem c1223trr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223trr.values = true := by
  decide +kernel
theorem c1223tr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1223trl c1223trr (by decide +kernel) c1223trl_closed c1223trr_closed
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1223tl c1223tr (by decide +kernel) c1223tl_closed c1223tr_closed
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 1064665597
noncomputable def c1224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0dcf04fc1c304c0103043c10ff00fcc3f33f000c03f03fc33fc
noncomputable def c1224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff330cc3fecff83f303f803ec0f8fcd0f373cdc0cb0fe
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1224t⟩
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tl.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tr.values = true := by
  decide +kernel
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 1064689597
noncomputable def c1225tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc10c3340ffc0c00400c100cf00f3c000c003f003fc0c0fc
noncomputable def c1225tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf3033033cc33f3000f803fe0cf343fcd300c80ffe
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1225t⟩
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tl.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tr.values = true := by
  decide +kernel
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 1064697597
noncomputable def c1226tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3430cd003040fc100c340ffc0c004c0fc000c00ff000ff00c01
noncomputable def c1226tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc3ff3cc0cc30f30cfcc003e00ff803320ff34c03203cc80ffe
noncomputable def c1226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1226tl c1226tr
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c1226t⟩
theorem c1226tl_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226tl.values = true := by
  decide +kernel
theorem c1226tr_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226tr.values = true := by
  decide +kernel
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1226tl c1226tr (by decide +kernel) c1226tl_closed c1226tr_closed
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 1064705597
noncomputable def c1227tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc30730010030430c103ff0cffc000c00ff0303f03001
noncomputable def c1227tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333cd0c33730cd0cf373fc1ccf040fc10ff07300d
noncomputable def c1227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c1227tll c1227tlr
noncomputable def c1227trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fe30cf80f3e33cf8c03ecff34c032000f8033e
noncomputable def c1227trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff3ccfcc0ff30ffcf303330ff80ffe33ff833f3
noncomputable def c1227tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c1227trl c1227trr
noncomputable def c1227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1227tl c1227tr
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1227t⟩
theorem c1227tll_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227tll.values = true := by
  decide +kernel
theorem c1227tlr_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227tlr.values = true := by
  decide +kernel
theorem c1227tl_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c1227tll c1227tlr (by decide +kernel) c1227tll_closed c1227tlr_closed
theorem c1227trl_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227trl.values = true := by
  decide +kernel
theorem c1227trr_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227trr.values = true := by
  decide +kernel
theorem c1227tr_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c1227trl c1227trr (by decide +kernel) c1227trl_closed c1227trr_closed
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1227tl c1227tr (by decide +kernel) c1227tl_closed c1227tr_closed
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 1064769597
noncomputable def c1228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf04fc1c304c0103043c10ff00fcc3f33f000c03f03fc33fc
noncomputable def c1228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff330cc3fecff83f303fb03200fb3fd33f43fd3ff70fe
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1228t⟩
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tl.values = true := by
  decide +kernel
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tr.values = true := by
  decide +kernel
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 1064777597
noncomputable def c1229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3dcf04fc1c304c0103043c10ff00fcc3f33f000c03f03fc33fc
noncomputable def c1229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3cffb0fe0ff8c3300f8ffdc0c83fdc3f4cfdcff40fe
noncomputable def c1229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1229tl c1229tr
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1229t⟩
theorem c1229tl_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tl.values = true := by
  decide +kernel
theorem c1229tr_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tr.values = true := by
  decide +kernel
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1229tl c1229tr (by decide +kernel) c1229tl_closed c1229tr_closed
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 1064785597
noncomputable def c1230tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f400c103f040ffc000c00ff0303f03001
noncomputable def c1230tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcf30330cfcc03fe0fff4c032000f80ffe
noncomputable def c1230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1230tl c1230tr
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1230t⟩
theorem c1230tl_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230tl.values = true := by
  decide +kernel
theorem c1230tr_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230tr.values = true := by
  decide +kernel
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1230tl c1230tr (by decide +kernel) c1230tl_closed c1230tr_closed
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 1128649537
noncomputable def c1231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc1c3c003c00c303003c0c01
noncomputable def c1231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf03e03fb0fec3370323f04c0d033403e
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1231t⟩
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tl.values = true := by
  decide +kernel
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tr.values = true := by
  decide +kernel
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 1128649597
noncomputable def c1232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc10f073c130040c100c303000f30c1
noncomputable def c1232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf0fe30cc0f300fb03e03370cdc0c80fe
noncomputable def c1232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1232tl c1232tr
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1232t⟩
theorem c1232tl_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tl.values = true := by
  decide +kernel
theorem c1232tr_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tr.values = true := by
  decide +kernel
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1232tl c1232tr (by decide +kernel) c1232tl_closed c1232tr_closed
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 21608673217
noncomputable def c1233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc10f073c130040c100c00f0c3c30c1
noncomputable def c1233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fec0ccc3300fb03e03370cdc0c80fe
noncomputable def c1233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1233tl c1233tr
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1233t⟩
theorem c1233tl_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tl.values = true := by
  decide +kernel
theorem c1233tr_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tr.values = true := by
  decide +kernel
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1233tl c1233tr (by decide +kernel) c1233tl_closed c1233tr_closed
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 1128689217
noncomputable def c1234tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330400c10c30730c1cccc03001000c003300ccc33001
noncomputable def c1234tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0ccc03e00cf8c33e33334c032cf304c0cd03334003e
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1234t⟩
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 2) c1234tl.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 2) c1234tr.values = true := by
  decide +kernel
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 2) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 2408697217
noncomputable def c1235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13c040c1c30430100c30303007301
noncomputable def c1235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f03e30cf0f2c33703203c803e
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1235t⟩
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tl.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tr.values = true := by
  decide +kernel
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 1128705217
noncomputable def c1236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f370320f370cd33373cd3034cc13f040c100c0c01c3040cd
noncomputable def c1236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcccf3cff8c33f3cc33eccf803eccc8f32c0fb0fe
noncomputable def c1236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1236tl c1236tr
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1236t⟩
theorem c1236tl_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tl.values = true := by
  decide +kernel
theorem c1236tr_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tr.values = true := by
  decide +kernel
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1236tl c1236tr (by decide +kernel) c1236tl_closed c1236tr_closed
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 1128713217
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303340cc10f3073cc10030430c1000c03001cc00730c1
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccccf303300ccc3333300f8033e33334c032000f8c33e
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 1128729537
noncomputable def c1238tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3cf0f33f000c3c300fc0ff0
noncomputable def c1238tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307ffc30073fc33f3cfc0ff0ffc
noncomputable def c1238tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1238tll c1238tlr
noncomputable def c1238trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff70fd33f4c3d0f073c13f040fd
noncomputable def c1238trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3fecff80fe3ff703200fb0fe
noncomputable def c1238tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1238trl c1238trr
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1238t⟩
theorem c1238tll_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tll.values = true := by
  decide +kernel
theorem c1238tlr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tlr.values = true := by
  decide +kernel
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1238tll c1238tlr (by decide +kernel) c1238tll_closed c1238tlr_closed
theorem c1238trl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238trl.values = true := by
  decide +kernel
theorem c1238trr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238trr.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1238trl c1238trr (by decide +kernel) c1238trl_closed c1238trr_closed
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 1128769237
noncomputable def c1239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf073c103073cc30070c1c33000c03333f000c03f03fc03cc
noncomputable def c1239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c33c3f803e03f83fe3ff43fdcff70fd30f40fd33f7032
noncomputable def c1239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1239tl c1239tr
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1239t⟩
theorem c1239tl_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tl.values = true := by
  decide +kernel
theorem c1239tr_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tr.values = true := by
  decide +kernel
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1239tl c1239tr (by decide +kernel) c1239tl_closed c1239tr_closed
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 1128769257
noncomputable def c1240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c1c3043c130043cccf300c103333f03fc30f000c00f00fc30cc
noncomputable def c1240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330ffb3fe03fb03200fb0fecff4cfd0ff40fd00f4c3dc3f4ffd
noncomputable def c1240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1240tl c1240tr
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1240t⟩
theorem c1240tl_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tl.values = true := by
  decide +kernel
theorem c1240tr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tr.values = true := by
  decide +kernel
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1240tl c1240tr (by decide +kernel) c1240tl_closed c1240tr_closed
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 1128769277
noncomputable def c1241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf04fc1c304c0103043c10f300ccc3333f000c03f03fc33cc
noncomputable def c1241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe30cf0fe00f80fe0ffb3fd3ff4cfd03f70fd0ff7032
noncomputable def c1241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1241tl c1241tr
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1241t⟩
theorem c1241tl_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tl.values = true := by
  decide +kernel
theorem c1241tr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tr.values = true := by
  decide +kernel
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1241tl c1241tr (by decide +kernel) c1241tl_closed c1241tr_closed
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 1128769337
noncomputable def c1242tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cc30330cccc0ffc333f003fc33ff000fc03f30cfcc33330000c0333003cc033f0
noncomputable def c1242tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f043fc10cf043cc1cf30733c1cc30400c10c304300103f30cfcccc0040cc1
noncomputable def c1242tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c1242tll c1242tlr
noncomputable def c1242trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffd03ff4cffd0cff43cfdcf3f733fd033f430fdcc3f73f3dcc0f7333d303f4ccfd
noncomputable def c1242trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ffb303330ff8ccfe00ff80ffe33cf8c33e03cf8c03e300c8003e00cf8c0fe
noncomputable def c1242tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212989) c1242trl c1242trr
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1242t⟩
theorem c1242tll_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tll.values = true := by
  decide +kernel
theorem c1242tlr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tlr.values = true := by
  decide +kernel
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c1242tll c1242tlr (by decide +kernel) c1242tll_closed c1242tlr_closed
theorem c1242trl_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242trl.values = true := by
  decide +kernel
theorem c1242trr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242trr.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212989) c1242trl c1242trr (by decide +kernel) c1242trl_closed c1242trr_closed
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 1128769377
noncomputable def c1243tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf330cc0f30ff000c03f0cfc00cc
noncomputable def c1243tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f4c3d03f73c103070c10f04fc1
noncomputable def c1243tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1243tll c1243tlr
noncomputable def c1243trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfb3323ccb0320ff73fd3ff4332
noncomputable def c1243trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fccc33c3f83fecff8cf3
noncomputable def c1243tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1243trl c1243trr
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1243t⟩
theorem c1243tll_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tll.values = true := by
  decide +kernel
theorem c1243tlr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tlr.values = true := by
  decide +kernel
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1243tll c1243tlr (by decide +kernel) c1243tll_closed c1243tlr_closed
theorem c1243trl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243trl.values = true := by
  decide +kernel
theorem c1243trr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243trr.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1243trl c1243trr (by decide +kernel) c1243trl_closed c1243trr_closed
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 1128769397
noncomputable def c1244tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300133f30300130f30cccc00f300fcccffc00ff00ffc033f0000c003f0ccfc0c0cc
noncomputable def c1244tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcf4c0fdcc0f43fc1cff07333dccf073cc10cf040cc10c30730c10f3040fc1
noncomputable def c1244tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1244tll c1244tlr
noncomputable def c1244trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33e000f8c03ecfff4cffd0fff4c032ccff73cfd0cff4ccfdcc3f40cfd0f3f40ffd
noncomputable def c1244trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf3f33ccccf30330cccc0f3303ff803fe30ff8c0fe03cf8cf3e333f8cffe
noncomputable def c1244tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c1244trl c1244trr
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1244t⟩
theorem c1244tll_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tll.values = true := by
  decide +kernel
theorem c1244tlr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tlr.values = true := by
  decide +kernel
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1244tll c1244tlr (by decide +kernel) c1244tll_closed c1244tlr_closed
theorem c1244trl_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244trl.values = true := by
  decide +kernel
theorem c1244trr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244trr.values = true := by
  decide +kernel
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c1244trl c1244trr (by decide +kernel) c1244trl_closed c1244trr_closed
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 1128769437
noncomputable def c1245tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffc0c3cf0f33f000c3c300fc0ff0
noncomputable def c1245tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1fff0c0103073fc33f3cfc0ff0ffc
noncomputable def c1245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1245tll c1245tlr
noncomputable def c1245trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f4c3dcf04fc1ff040fd
noncomputable def c1245trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c3f83fecff803e3ff7ffdc0c80fe
noncomputable def c1245tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1245trl c1245trr
noncomputable def c1245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1245tl c1245tr
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1245t⟩
theorem c1245tll_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tll.values = true := by
  decide +kernel
theorem c1245tlr_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tlr.values = true := by
  decide +kernel
theorem c1245tl_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1245tll c1245tlr (by decide +kernel) c1245tll_closed c1245tlr_closed
theorem c1245trl_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245trl.values = true := by
  decide +kernel
theorem c1245trr_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245trr.values = true := by
  decide +kernel
theorem c1245tr_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1245trl c1245trr (by decide +kernel) c1245trl_closed c1245trr_closed
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1245tl c1245tr (by decide +kernel) c1245tl_closed c1245tr_closed
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 1128769457
noncomputable def c1246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf04fc1c304c0103043c10ff00fcc3f33f000c03f03fc33fc
noncomputable def c1246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe30cf0fe00f80fe0ffb3fd3ff4cfd03f70fd0ff7032
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1246t⟩
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tl.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tr.values = true := by
  decide +kernel
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 1128769477
noncomputable def c1247tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fccff30fc33f3cfc3fc3ff000c03f0cfc00fc
noncomputable def c1247tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f73c13f07fc103070c1fff0c01f0043c1
noncomputable def c1247tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1247tll c1247tlr
noncomputable def c1247trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8ffdfff7032f3f43fd03f70fd33f73fd
noncomputable def c1247trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf3fe3ffbffe33fbcfef0f80fec3f83fe
noncomputable def c1247tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1247trl c1247trr
noncomputable def c1247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1247tl c1247tr
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1247t⟩
theorem c1247tll_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tll.values = true := by
  decide +kernel
theorem c1247tlr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tlr.values = true := by
  decide +kernel
theorem c1247tl_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1247tll c1247tlr (by decide +kernel) c1247tll_closed c1247tlr_closed
theorem c1247trl_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247trl.values = true := by
  decide +kernel
theorem c1247trr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247trr.values = true := by
  decide +kernel
theorem c1247tr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1247trl c1247trr (by decide +kernel) c1247trl_closed c1247trr_closed
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1247tl c1247tr (by decide +kernel) c1247tl_closed c1247tr_closed
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 1128769537
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf04fc1c304c0103043c10ff00fcc3f33f000c03f03fc33fc
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe30cf0fe00f80fe0ffb3fd3ff4cfd03f70fd0ff7032
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 1128769557
noncomputable def c1249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf04fc1c304c0103043c10ff00fcc3f33f000c03f03fc33fc
noncomputable def c1249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe30cf0fe00f80fe0ffb3fd3ff4cfd03f70fd0ff7032
noncomputable def c1249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1249tl c1249tr
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1249t⟩
theorem c1249tl_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tl.values = true := by
  decide +kernel
theorem c1249tr_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tr.values = true := by
  decide +kernel
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1249tl c1249tr (by decide +kernel) c1249tl_closed c1249tr_closed
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 1128769597
noncomputable def c1250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3dcf04fc1c304c0103043c10ff00fcc3f33f000c03f03fc33fc
noncomputable def c1250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3cffb0fe0ff8c3300f8ffdc0c83fdc3f4cfdcff40fe
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1250t⟩
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tl.values = true := by
  decide +kernel
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tr.values = true := by
  decide +kernel
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 1128777217
noncomputable def c1251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3303fb0fec0c80fdc3f403e3f043c1cf040c100c0c01c304c3d
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1251t⟩
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  decide +kernel
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 8808793217
noncomputable def c1252tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c10f3073cc1cc30400c10c3040cc10c0043f30cfcc33330000c0333003cc33001
noncomputable def c1252tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3f433fd333f730fd033f43cfd303f7333dcfcf73fc103f043fc1cc0f430fd
noncomputable def c1252tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209857) c1252tll c1252tlr
noncomputable def c1252trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3fe333f803fe33cf8c33e03cf8c0fe300f8c032000f83ffd03ff4cffdcfff4033e
noncomputable def c1252trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3ccfcf00f3cc0cf3333cc3cf0ffcf33f303fcc03f333ffb30330cfcf3ff3
noncomputable def c1252tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c1252trl c1252trr
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1252t⟩
theorem c1252tll_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tll.values = true := by
  decide +kernel
theorem c1252tlr_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tlr.values = true := by
  decide +kernel
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209857) c1252tll c1252tlr (by decide +kernel) c1252tll_closed c1252tlr_closed
theorem c1252trl_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252trl.values = true := by
  decide +kernel
theorem c1252trr_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252trr.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c1252trl c1252trr (by decide +kernel) c1252trl_closed c1252trr_closed
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 21608793217
noncomputable def c1253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fdc3f4cfd30f73c13f040fdc304c0103073f000c03f03fc03c1
noncomputable def c1253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff3fcc3f3cfcc0ffcffb0fe0ff803e3ff703203f8c33
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1253t⟩
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tl.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tr.values = true := by
  decide +kernel
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 1192689337
noncomputable def c1254tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330c10330400c10c00730010c3043330cccc33030000c0303000cc0c00c
noncomputable def c1254tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fecc0cc033e000f8c03e30cf80ccd3333400cdcf307300d30334c032
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1254t⟩
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tl.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tr.values = true := by
  decide +kernel
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 1192689357
noncomputable def c1255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3303fb0fec0c8c0d00c803e0307001300700c00c000c00070c1
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1255t⟩
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  decide +kernel
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 1192689437
noncomputable def c1256tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3040cc1cc00400c10c3073330300f00330000c330300ccc03001
noncomputable def c1256tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303fb3033300f8033e30cf8cccd300c8c0cdcf307300d03334003e
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1256t⟩
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tl.values = true := by
  decide +kernel
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tr.values = true := by
  decide +kernel
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 1192689537
noncomputable def c1257t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3303303cf8c0fe300cb300d00f34003e0330430010030430f0000c00f30300f033c1
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c1257t⟩
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257t.values = true := by
  decide +kernel
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 1192689557
noncomputable def c1258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f8c33c0fb03200f80fe33040c1c30703c00c003c3004c0d
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1258t⟩
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  decide +kernel
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 15272713217
noncomputable def c1259tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc0fcf00cfc03f30000c330300ccc0f0f0
noncomputable def c1259tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33343f0d30337300d3ffc0300100304330d
noncomputable def c1259tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1259tll c1259tlr
noncomputable def c1259tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc333f03cfcc03f0cccc0f33030ff3033303f80cfe033c80fcd0ff34c032000f80333
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1259t⟩
theorem c1259tll_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tll.values = true := by
  decide +kernel
theorem c1259tlr_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tlr.values = true := by
  decide +kernel
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1259tll c1259tlr (by decide +kernel) c1259tll_closed c1259tlr_closed
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tr.values = true := by
  decide +kernel
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 1192729537
noncomputable def c1260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c130040c13ff03fccff3ffc33f0ff0f0f03f000c3c30cfc3cfc
noncomputable def c1260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c33c3f803e03f83fe3ff43fdcff4c3dcf04fc133f7032
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1260t⟩
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tl.values = true := by
  decide +kernel
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tr.values = true := by
  decide +kernel
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 1192769257
noncomputable def c1261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c130040c1c3040cc00c00f0c3c30cc
noncomputable def c1261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fec3fb0323f0403d30f403e
noncomputable def c1261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1261tl c1261tr
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1261t⟩
theorem c1261tl_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tl.values = true := by
  decide +kernel
theorem c1261tr_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tr.values = true := by
  decide +kernel
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1261tl c1261tr (by decide +kernel) c1261tl_closed c1261tr_closed
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 1192769337
noncomputable def c1262tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cc30330cccc0ffc333f003fc33ff000fc03f30cfcc33330000c0333003cc033f0
noncomputable def c1262tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f043fc10cf043cc1cf30733c1cc30400c10c304300103f30cfcccc0040cc1
noncomputable def c1262tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c1262tll c1262tlr
noncomputable def c1262trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ff43ffdccff73cfd0cff40ffd333f730fd033f73f3dcc0f7333d0c3f43cfd
noncomputable def c1262trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ffb303330ff8ccfe00ff80ffe33cf8c33e03cf8c03e300c8003e00cf8c0fe
noncomputable def c1262tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212989) c1262trl c1262trr
noncomputable def c1262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c1262tl c1262tr
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1262t⟩
theorem c1262tll_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262tll.values = true := by
  decide +kernel
theorem c1262tlr_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262tlr.values = true := by
  decide +kernel
theorem c1262tl_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c1262tll c1262tlr (by decide +kernel) c1262tll_closed c1262tlr_closed
theorem c1262trl_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262trl.values = true := by
  decide +kernel
theorem c1262trr_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262trr.values = true := by
  decide +kernel
theorem c1262tr_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212989) c1262trl c1262trr (by decide +kernel) c1262trl_closed c1262trr_closed
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c1262tl c1262tr (by decide +kernel) c1262tl_closed c1262tr_closed
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 1192769377
noncomputable def c1263tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304fcc30043cc00c00ccc3333cc
noncomputable def c1263tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8ffdfff4cfd3304fc130f7cfd
noncomputable def c1263tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1263tll c1263tlr
noncomputable def c1263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf33fccc33cff8ffe33cf0feccf80fec0fb3323cc803e0cf83fe
noncomputable def c1263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1263tl c1263tr
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1263t⟩
theorem c1263tll_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tll.values = true := by
  decide +kernel
theorem c1263tlr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tlr.values = true := by
  decide +kernel
theorem c1263tl_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1263tll c1263tlr (by decide +kernel) c1263tll_closed c1263tlr_closed
theorem c1263tr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tr.values = true := by
  decide +kernel
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1263tl c1263tr (by decide +kernel) c1263tl_closed c1263tr_closed
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 1192769437
noncomputable def c1264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fc3ff0cfcf3f03fcf0f00fc00c3c3030f30fc
noncomputable def c1264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe30cf03200f80fe30f4cfd30040c1c307cfd
noncomputable def c1264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1264tl c1264tr
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1264t⟩
theorem c1264tl_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tl.values = true := by
  decide +kernel
theorem c1264tr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tr.values = true := by
  decide +kernel
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1264tl c1264tr (by decide +kernel) c1264tl_closed c1264tr_closed
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 1192769537
noncomputable def c1265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c1cf040c1cff0c01c3040fcc3f33f000c03f03fc03fc
noncomputable def c1265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8c3303fb0fe0ff8ffdc0c83fd30f4cfdcff403e
noncomputable def c1265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1265tl c1265tr
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1265t⟩
theorem c1265tl_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tl.values = true := by
  decide +kernel
theorem c1265tr_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tr.values = true := by
  decide +kernel
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1265tl c1265tr (by decide +kernel) c1265tl_closed c1265tr_closed
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 1192769557
noncomputable def c1266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3303fb0fec0c8fc130f403e0f040c1c3070fc00c00fc30073c1
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1266t⟩
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  decide +kernel
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 1192777217
noncomputable def c1267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3303fb0fec0c80fdc3f403e3f043c1cf040c100c0c01c304c3d
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1267t⟩
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  decide +kernel
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 2536641297
noncomputable def c1268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0c1c0c803e0f30c0100c000c03300c1
noncomputable def c1268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfcfccff303cf0f30fcc00f
noncomputable def c1268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1268tl c1268tr
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1268t⟩
theorem c1268tl_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tl.values = true := by
  decide +kernel
theorem c1268tr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tr.values = true := by
  decide +kernel
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1268tl c1268tr (by decide +kernel) c1268tl_closed c1268tr_closed
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 2536641337
noncomputable def c1269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33f03ec0c803e30cc0c1c30400c00c30303004cc1
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1269t⟩
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  decide +kernel
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 3816689217
noncomputable def c1270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33f03ec0c803e30cf0c13304c0100c3030030400d
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1270t⟩
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270t.values = true := by
  decide +kernel
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 8936657217
noncomputable def c1271t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033cc032000fb303300304030d000c033300c0040ccd
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1271t⟩
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271t.values = true := by
  decide +kernel
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 8936665217
noncomputable def c1272tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd0030700c10c3043001000c03330cccc33001
noncomputable def c1272tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033f033ecc0ccc03e33334c032000f8033e
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199885) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c1272t⟩
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tl.values = true := by
  decide +kernel
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tr.values = true := by
  decide +kernel
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199885) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 8936689217
noncomputable def c1273tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330400c10c30730c1cccc03001000c003300ccc33001
noncomputable def c1273tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033c033e30cfb3033300c8003ecf3040ccd33334c03e
noncomputable def c1273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1273tl c1273tr
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1273t⟩
theorem c1273tl_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273tl.values = true := by
  decide +kernel
theorem c1273tr_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273tr.values = true := by
  decide +kernel
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1273tl c1273tr (by decide +kernel) c1273tl_closed c1273tr_closed
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 8936713217
noncomputable def c1274t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33033c0cf3cc0cc033300fcc0ccd300c83001000c0333000304003e
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1274t⟩
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274t.values = true := by
  decide +kernel
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 8936737217
noncomputable def c1275tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3333d3ccf7f0c100304f0c10ccf7f3300c0073330000c033303ccc33001
noncomputable def c1275tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cff033fc03e300c8003ecc0cf3cfd3f3f7ccfd033f4ccfd0f3f7fcfd
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1275t⟩
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275tl.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275tr.values = true := by
  decide +kernel
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 8936745217
noncomputable def c1276tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccfdf33f7f0c100304f0c1033f7f3300c0073330000c033303ccc33001
noncomputable def c1276tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cff033ff33ecccf8f33ecc0cc003ef00fbfcfdcf3f4fcfd300c8333e
noncomputable def c1276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c1276tl c1276tr
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1276t⟩
theorem c1276tl_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tl.values = true := by
  decide +kernel
theorem c1276tr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tr.values = true := by
  decide +kernel
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c1276tl c1276tr (by decide +kernel) c1276tl_closed c1276tr_closed
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 8936777217
noncomputable def c1277t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0cf033fb3033000f80cfd300c800fe0ccf403c10c0f43001000c033300030400fd
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1277t⟩
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277t.values = true := by
  decide +kernel
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 8936793217
noncomputable def c1278t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff33033c003ecc0cc03f3003040cfd000c033300c004c032
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1278t⟩
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278t.values = true := by
  decide +kernel
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 10216649217
noncomputable def c1279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340c1c30730100c0c010c04f01
noncomputable def c1279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc0f033c03ec0c80f2c3c8c33
noncomputable def c1279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1279tl c1279tr
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1279t⟩
theorem c1279tl_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tl.values = true := by
  decide +kernel
theorem c1279tr_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tr.values = true := by
  decide +kernel
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1279tl c1279tr (by decide +kernel) c1279tl_closed c1279tr_closed
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 10216689217
noncomputable def c1280tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c010cc073001cccc030010f0073c3000cc33030000c030300f0c03330
noncomputable def c1280tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcd30334cc0dcf304c00d30c3730c10330400c10fc073f010c3043cc1
noncomputable def c1280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209665) c1280tll c1280tlr
noncomputable def c1280trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33e30cf80c3e000f8c03e330f8c0f2333c8cc3233334c03230cc8c3f2
noncomputable def c1280trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf33cc3cf3033f30cf3333f300fcf03f30f3cf0cf3333cf3cf330f
noncomputable def c1280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c1280trl c1280trr
noncomputable def c1280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1280tl c1280tr
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0xcc3300), c1280t⟩
theorem c1280tll_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280tll.values = true := by
  decide +kernel
theorem c1280tlr_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280tlr.values = true := by
  decide +kernel
theorem c1280tl_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209665) c1280tll c1280tlr (by decide +kernel) c1280tll_closed c1280tlr_closed
theorem c1280trl_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280trl.values = true := by
  decide +kernel
theorem c1280trr_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280trr.values = true := by
  decide +kernel
theorem c1280tr_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c1280trl c1280trr (by decide +kernel) c1280trl_closed c1280trr_closed
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1280tl c1280tr (by decide +kernel) c1280tl_closed c1280tr_closed
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 11496649217
noncomputable def c1281tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300d300cb30c10cf0733c1cc00400c1000c0c0300c00430c1
noncomputable def c1281tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cfccf3f30333c3ccc0cf03cf8cf3ecccc8003e300f8c0fe
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1281t⟩
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281tl.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281tr.values = true := by
  decide +kernel
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 21736657217
noncomputable def c1282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0d003700dcf070c10f04fc13004001c0073f000c03f03fc00c1
noncomputable def c1282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30cc0ff0ff80fec3fb3fec0c8fcd00c83cdc334ccdcf3403e
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1282t⟩
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tl.values = true := by
  decide +kernel
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tr.values = true := by
  decide +kernel
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 21736665217
noncomputable def c1283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3034ccd0f073c13f04c0103073f000c03f03fc30c1
noncomputable def c1283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff0ffb3fe30cf03e03fb032cf34fcd00fb0fe
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1283t⟩
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tl.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tr.values = true := by
  decide +kernel
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 21736673217
noncomputable def c1284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cd33343cd3f043c1cf04c0d0304ff030043f000c0cf0cfc30c1
noncomputable def c1284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fccf3c0ff0ffc0cc3fecff80fec0c803ec3f8c33
noncomputable def c1284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1284tl c1284tr
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1284t⟩
theorem c1284tl_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tl.values = true := by
  decide +kernel
theorem c1284tr_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tr.values = true := by
  decide +kernel
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1284tl c1284tr (by decide +kernel) c1284tl_closed c1284tr_closed
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 21736713217
noncomputable def c1285t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3303fc0cf3cc0cc0f3300fcc0fcd300c83001000c033f000304003e
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1285t⟩
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285t.values = true := by
  decide +kernel
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 21736737217
noncomputable def c1286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3dff04c3dcf070c10f04fc1f007ff030073f000c03f03fc00c1
noncomputable def c1286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffcffb0fe0ff8c3300fbffdc0cb3fdf3f43fd3ff40fe
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1286t⟩
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tl.values = true := by
  decide +kernel
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tr.values = true := by
  decide +kernel
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 21736745217
noncomputable def c1287tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffd0fff400c13c3f7f0fdfcfc03001000c033f03cfc3f001
noncomputable def c1287tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fff03fcf3fefcffb3033000fbf03effff4c032f00c833fe
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1287t⟩
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 2) c1287tl.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 2) c1287tr.values = true := by
  decide +kernel
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 2) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 21736777217
noncomputable def c1288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f4fc10f073c130f4c0103073f000c03f03fc30c1
noncomputable def c1288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff0ffb3fe30cc03e03f8ffd0ff73fdc0cb0fe
noncomputable def c1288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1288tl c1288tr
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1288t⟩
theorem c1288tl_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tl.values = true := by
  decide +kernel
theorem c1288tr_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tr.values = true := by
  decide +kernel
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1288tl c1288tr (by decide +kernel) c1288tl_closed c1288tr_closed
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 21736793217
noncomputable def c1289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fd30f73c13f04cfdc304c0103073f000c03f03fc03c1
noncomputable def c1289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03ff3f33fcf0ff30cc3fecff80fec0c803ec3f83f3
noncomputable def c1289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1289tl c1289tr
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1289t⟩
theorem c1289tl_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tl.values = true := by
  decide +kernel
theorem c1289tr_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tr.values = true := by
  decide +kernel
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1289tl c1289tr (by decide +kernel) c1289tl_closed c1289tr_closed
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 23016649217
noncomputable def c1290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc133043c1cf040c100c303030070c1
noncomputable def c1290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3303fc0fec0c803ec0fb0fe
noncomputable def c1290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1290tl c1290tr
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1290t⟩
theorem c1290tl_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tl.values = true := by
  decide +kernel
theorem c1290tr_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tr.values = true := by
  decide +kernel
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1290tl c1290tr (by decide +kernel) c1290tl_closed c1290tr_closed
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 1320969297
noncomputable def c1291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f3703200f8c0100c0cf003300c1
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1291t⟩
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  decide +kernel
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 2600969297
noncomputable def c1292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33043c130040c1c304cf003300f000c3030c3c0001
noncomputable def c1292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe003c03ec0f80fecf340323f04c0d0f37032
noncomputable def c1292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1292tl c1292tr
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1292t⟩
theorem c1292tl_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tl.values = true := by
  decide +kernel
theorem c1292tr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tr.values = true := by
  decide +kernel
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1292tl c1292tr (by decide +kernel) c1292tl_closed c1292tr_closed
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 3880969297
noncomputable def c1293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc10f04c0103070c1c3c0cf000c303003c00cc
noncomputable def c1293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe003c03ec0f80fecf340323f04c0d0f37032
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1293t⟩
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tl.values = true := by
  decide +kernel
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tr.values = true := by
  decide +kernel
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 7720969297
noncomputable def c1294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f3703200f8c0100c0cf003300c1
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1294t⟩
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  decide +kernel
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 9000969297
noncomputable def c1295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc1c004c010304cf003300f000c3030c3c0001
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f800f00fb03e03fb3cd00c8c0dcf04fc10f37032
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1295t⟩
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tl.values = true := by
  decide +kernel
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 10280969297
noncomputable def c1296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc10f04c0103070c1c3c0cf000c303003c00cc
noncomputable def c1296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe003c03ec0f80fecf340323f04c0d0f37032
noncomputable def c1296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1296tl c1296tr
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1296t⟩
theorem c1296tl_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tl.values = true := by
  decide +kernel
theorem c1296tr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tr.values = true := by
  decide +kernel
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1296tl c1296tr (by decide +kernel) c1296tl_closed c1296tr_closed
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 15400969297
noncomputable def c1297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f3703200f8c0100c0cf003300c1
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1297t⟩
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  decide +kernel
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 16680969297
noncomputable def c1298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff03230c803e30040c100c0cf003303cd
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1298t⟩
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  decide +kernel
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 20520969297
noncomputable def c1299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc10f04c0103070c1c3c0cf000c303003c00cc
noncomputable def c1299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff03e03fb0fecf370323f04c0d0f3403e
noncomputable def c1299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1299tl c1299tr
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1299t⟩
theorem c1299tl_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tl.values = true := by
  decide +kernel
theorem c1299tr_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tr.values = true := by
  decide +kernel
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1299tl c1299tr (by decide +kernel) c1299tl_closed c1299tr_closed
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 21800969297
noncomputable def c1300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f3703200f8c0100c0cf003300c1
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1300t⟩
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  decide +kernel
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 424969397
noncomputable def c1301tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c0c333f03fc000cccc30f000c303030c0cf0
noncomputable def c1301tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc130340c1c304cc1cf30c0103330cc0f30f01
noncomputable def c1301tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c1301tll c1301tlr
noncomputable def c1301trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f200fb032cccb0f20f373cd03370cd3334fcd
noncomputable def c1301trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc030c0f303cff80030cfb33ec3fb003
noncomputable def c1301tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1301trl c1301trr
noncomputable def c1301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1301tl c1301tr
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1301t⟩
theorem c1301tll_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tll.values = true := by
  decide +kernel
theorem c1301tlr_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tlr.values = true := by
  decide +kernel
theorem c1301tl_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c1301tll c1301tlr (by decide +kernel) c1301tll_closed c1301tlr_closed
theorem c1301trl_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301trl.values = true := by
  decide +kernel
theorem c1301trr_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301trr.values = true := by
  decide +kernel
theorem c1301tr_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1301trl c1301trr (by decide +kernel) c1301trl_closed c1301trr_closed
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1301tl c1301tr (by decide +kernel) c1301tl_closed c1301tr_closed
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 552969397
noncomputable def c1302tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330c03333f03fc300c03c30f000c3030ccc0cf0
noncomputable def c1302tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc13034cc10f073c13c040c10f333cc30070c1
noncomputable def c1302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c1302tll c1302tlr
noncomputable def c1302trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f200f8c32cccb0f23f3403233343cdcf37032
noncomputable def c1302trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc030c0f303c3f83fe0cfb33e03fb3fe
noncomputable def c1302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1302trl c1302trr
noncomputable def c1302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1302tl c1302tr
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1302t⟩
theorem c1302tll_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tll.values = true := by
  decide +kernel
theorem c1302tlr_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tlr.values = true := by
  decide +kernel
theorem c1302tl_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c1302tll c1302tlr (by decide +kernel) c1302tll_closed c1302tlr_closed
theorem c1302trl_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302trl.values = true := by
  decide +kernel
theorem c1302trr_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302trr.values = true := by
  decide +kernel
theorem c1302tr_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1302trl c1302trr (by decide +kernel) c1302trl_closed c1302trr_closed
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1302tl c1302tr (by decide +kernel) c1302tl_closed c1302tr_closed
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 616969397
noncomputable def c1303tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cd0fc0400c10f0040fcc0c0043301033303ff0003303cf0000c030f00cfc003cc
noncomputable def c1303tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c0f030000c003e030f80c0330fc8c0f2333c8c332300c8cc3233cc8cff2
noncomputable def c1303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1303tl c1303tr
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1303t⟩
theorem c1303tl_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tl.values = true := by
  decide +kernel
theorem c1303tr_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tr.values = true := by
  decide +kernel
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1303tl c1303tr (by decide +kernel) c1303tl_closed c1303tr_closed
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118
