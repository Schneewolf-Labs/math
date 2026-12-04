import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c621M : Machine 4 := unpackMachine4 10191011217
noncomputable def c621tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1cd85e79e61c40000003107021cd84079e61c47361000798711cd85641e61c4736141e7987100000f6d64c7400003db584010000096d64c7400000000c4010000000000c0000006d64c3000000164c3100401cd6d641829
noncomputable def c621tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1cd85640f71b8736101e3dc6e00735e3db856801cd0096e15a0073503db8568736100025c6e0001cf6d6344800075930cd120001c96d6344801cd6d64ca0e00001b5841c0801cd00000a0e0001c00033448000759061436
noncomputable def c621tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1278281474) c621tll c621tlr
noncomputable def c621trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x36171641e78fcd85c01e79e3f36171b59078fc00070096d6370001de3db58dcd85c00079e3f361700000789c734a000009030000103db587c01cd41e614861cd85e78f71b801cd01e6148600735e798521801cd00025b2b
noncomputable def c621trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x735441e78f631cd51e79e3d8c735459078f6300751b5903d8c735400078f631cd50079e3d8c01cd01e3db5300735078f6d4c734a3db5904f36171e79e78fc734a25b5904f0001d640f6d4c01cd79e3db53
noncomputable def c621tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 237890754289215) c621trl c621trr
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 126861554474094) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 6 0x79e79079e01e79641e00079e3db40f6c025b3db5896d66d64db59079e3d078f01e3d640f0002564c30000c0000), (unpackWindows 4 3 6 0x1cd8401cd0001c0000), c621t⟩
theorem c621tll_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tll.values = true := by
  decide +kernel
theorem c621tlr_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tlr.values = true := by
  decide +kernel
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1278281474) c621tll c621tlr (by decide +kernel) c621tll_closed c621tlr_closed
theorem c621trl_closed : every (GhostNGram.checkLocal c621M c621S 2) c621trl.values = true := by
  decide +kernel
theorem c621trr_closed : every (GhostNGram.checkLocal c621M c621S 2) c621trr.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 237890754289215) c621trl c621trr (by decide +kernel) c621trl_closed c621trr_closed
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 2) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 126861554474094) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 15310883237
noncomputable def c622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32f3300c100c300c33330c1
noncomputable def c622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccf3f3cbc0ec0cfcf3
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c622t⟩
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tl.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tr.values = true := by
  decide +kernel
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 15310883337
noncomputable def c623tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf30e3c038fc0e0c3c800c100cc83cf23cf30f0cc3f330330c000c00c0c0fc30ffcc
noncomputable def c623tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc3ffff3fcfc3f33cfccfff3f33cfc0f33c3cfc333f00cfcc33f3cccfcf3
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65294) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c623t⟩
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tl.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tr.values = true := by
  decide +kernel
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 2) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65294) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 15310883377
noncomputable def c624tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330e00cc830f23c0383fcc000c0f0cc0cf3000c1
noncomputable def c624tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc0ff30cffc03f3f00ccc0f33c3cc33f3
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c624t⟩
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tl.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tr.values = true := by
  decide +kernel
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 2) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 15310883477
noncomputable def c625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcf3c0cccf30ffc33233cbcfc00c0cfc0307c0e
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c625t⟩
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  decide +kernel
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 15310883597
noncomputable def c626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcf3c0cccf30ffc33233cbcfc00c0cfc0307c0e
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c626t⟩
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  decide +kernel
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 21710883237
noncomputable def c627t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3cc33ff0c3c8f00ef00cc0fcc0030400cc000c0000c00f300332
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c627t⟩
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 2) c627t.values = true := by
  decide +kernel
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 21710883337
noncomputable def c628tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c803320c3c800c1000c00f3003f300cc1
noncomputable def c628tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcfff30cfffc3f33fc3bc0333c3cfcff3
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c628t⟩
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tl.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tr.values = true := by
  decide +kernel
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 2) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 21710883397
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0330f3c8f00e3fc380332000c00fcc0030430f2
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffff3fccfff30cfffc3f33c3cc0cf300fcc0ff3
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 2) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 21710883497
noncomputable def c630t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff3c03bc0333c3cc0332000c00ffc0030430f2
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c630t⟩
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 2) c630t.values = true := by
  decide +kernel
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 21710883597
noncomputable def c631t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfffc0333c3cc0ff300cc830f2000c00ffc00304f00e
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c631t⟩
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 2) c631t.values = true := by
  decide +kernel
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 22990931217
noncomputable def c632tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c803320c3c80cc1000c00f30003040fcd
noncomputable def c632tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcfff30cfffc3f33fc3bc0333c3cfcff3
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c632t⟩
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tl.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tr.values = true := by
  decide +kernel
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 2) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 22991011217
noncomputable def c633tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc38f00e0cc3833f203cc830f20ffc80ffd03f04ffc13c304003003fc000c13cf040332
noncomputable def c633tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfff0cffc0ffff03fc3ff3f00ffc3ff0cfccf0f330fcfc0333cf38ffce303cccff3
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c633t⟩
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tl.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tr.values = true := by
  decide +kernel
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 2) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 21283237
noncomputable def c634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30efc3833233cbc0e30300c100c3030ccc0cc1
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c634t⟩
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  decide +kernel
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 85283297
noncomputable def c635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec00ccf23ccbf32f3cb0c10ccbc0c00c0c0c0307332
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c635t⟩
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  decide +kernel
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 149283297
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c304032c0c800100c0c0cf0300c1
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fcf2f03bf320ccb3323cc8cf2
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 213283297
noncomputable def c637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fcf2f03bf32ccc8f3233cbc3200c8c3203040303033c0cc304332
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c637t⟩
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  decide +kernel
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 277283297
noncomputable def c638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf003f3cbf3233cbc0ecccb0c10ccbc0c00c0c0c0304f32
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c638t⟩
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  decide +kernel
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 405291297
noncomputable def c639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c00c33233cbc0e30300c100c0c3000300cd
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c639t⟩
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  decide +kernel
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 405355297
noncomputable def c640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f303f03bf0ec00c0cd0cc8c0c00c0c300304cf2
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c640t⟩
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  decide +kernel
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 405371297
noncomputable def c641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30030cc8cf2f0380c100c0c3030300fd
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c641t⟩
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  decide +kernel
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 405411297
noncomputable def c642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80c10f040fd0fc0c0c00c0c303cc0f0c
noncomputable def c642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3c00f303c30fcce3fcbc0efc3bfce
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c642t⟩
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tl.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tr.values = true := by
  decide +kernel
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 405435297
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80c103f43323cc0c0c00c0c300cc0f0c
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3cc0f0c30f0ffcef03bf0ef33b003
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 469283297
noncomputable def c644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300333c800ef0380c100c0c0c3004332
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c644t⟩
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  decide +kernel
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 1877283297
noncomputable def c645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03b003300c33200c0c0c0304cf2
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c645t⟩
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  decide +kernel
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 8277283297
noncomputable def c646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03b003300c33200c0c0c0304cf2
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c646t⟩
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  decide +kernel
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 9557283297
noncomputable def c647t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00c000f3c03803320c3c8c0033c0c800320c0c80001000c0300c00307f032
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c647t⟩
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 2) c647t.values = true := by
  decide +kernel
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 10837283297
noncomputable def c648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8c32f0c8332f0300c100c000c3030032
noncomputable def c648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff00c00f303f003303bc0e000cc03
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c648t⟩
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tl.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tr.values = true := by
  decide +kernel
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 15957283297
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fc00ef03b003030433200c0c0c3004cf2
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 21077283297
noncomputable def c650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03833233c8ff23c300c100c00f030303c1
noncomputable def c650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c0f0c3cf0cc03f33bfcec00f303
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c650t⟩
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tl.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tr.values = true := by
  decide +kernel
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 22357283297
noncomputable def c651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03b003300c33200c0c0c0304cf2
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c651t⟩
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  decide +kernel
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 23637283297
noncomputable def c652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0300fc003303bc0ec00c33203c8c0c00c000c0304cf2
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c652t⟩
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  decide +kernel
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 725291297
noncomputable def c653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c10334c0c00c0c300033c0c
noncomputable def c653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc0e00cccf2ccc8f32fccbcf2
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c653t⟩
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tl.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tr.values = true := by
  decide +kernel
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 725299297
noncomputable def c654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd00cb0c100340cdf03000100c0c3030300c1
noncomputable def c654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cccf2f3cbc0eccc8f3230cbc320ccbf32
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c654t⟩
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tl.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tr.values = true := by
  decide +kernel
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 725307297
noncomputable def c655tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc030f3033c000cf0c033000c303030c3330
noncomputable def c655tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd3334cc1f0300c1c307cc1
noncomputable def c655tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c655tll c655tlr
noncomputable def c655trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300e33cbcf20038f32cf34332cccbf32
noncomputable def c655trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333300cf0330ccff0e0c3b30e3c380ce
noncomputable def c655tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c655trl c655trr
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c655t⟩
theorem c655tll_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tll.values = true := by
  decide +kernel
theorem c655tlr_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tlr.values = true := by
  decide +kernel
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c655tll c655tlr (by decide +kernel) c655tll_closed c655tlr_closed
theorem c655trl_closed : every (GhostNGram.checkLocal c655M c655S 1) c655trl.values = true := by
  decide +kernel
theorem c655trr_closed : every (GhostNGram.checkLocal c655M c655S 1) c655trr.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c655trl c655trr (by decide +kernel) c655trl_closed c655trr_closed
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 725331297
noncomputable def c656tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc103304300cccfc33ff00f0303f30cc3c00330000c330300ccc33cf0
noncomputable def c656tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ccccf333cc38ff0e300cc30f20f3c8cfcd03334c3cd00cc8f00e
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c656t⟩
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tl.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tr.values = true := by
  decide +kernel
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 2) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 725339297
noncomputable def c657tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0cd0fc0400c10f0333ff00c0303301cf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c657tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ccccf33300ccf30e3fc38cc33030383cf23c038033230f34cfcd0c3c8fc0e
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c657t⟩
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 2) c657tl.values = true := by
  decide +kernel
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 2) c657tr.values = true := by
  decide +kernel
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 2) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 725347297
noncomputable def c658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfcf2f03bf32ccc8f3233cb0cdc3040cdf03003030c0c0c0304332
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c658t⟩
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  decide +kernel
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 725371297
noncomputable def c659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfcf2f03bf32ccc8f3233cb0fdc3040fdf03003030c0c0c0304332
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c659t⟩
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  decide +kernel
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 725379297
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d03f7c0103070c1c030c0c00c0c300033c0c
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc0ef038033fcc8cf20ccb3323ccbcf2
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 725387297
noncomputable def c661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40c1c3040fdc030c0c00c0c300033c0c
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033303bc0e00cccf2ccc8f32fccbcf2
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c661t⟩
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tl.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 725419297
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf043fc10c0303c0c003073f30ccfc00c30000c33030cf0c33ff0
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330cccf3303c38ff0e300cc3cf23c0380332333f4cffd0c3c8fc0e
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 2) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 725427297
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb33203f40c1c3070fd3c3030ccc30c0c00c0c30f033f0c
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cfccef038ccec0cf3f23fcbcf2fcc8cf20fcbff2
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 789291297
noncomputable def c664t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0333c03800330003803320c3c8c00e003043001cc004000c000c030300c03000cd
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c664t⟩
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 2) c664t.values = true := by
  decide +kernel
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 789355297
noncomputable def c665tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33733010030430c10c0333001000c03030030c33c01
noncomputable def c665tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33300c38c033330cccc0e0c3c8c00e3c038fc0e
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c665t⟩
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tl.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tr.values = true := by
  decide +kernel
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 2) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 789371297
noncomputable def c666t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00e300cc03320c3c8c00ecc00400c1000c030300c03000fd
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c666t⟩
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 2) c666t.values = true := by
  decide +kernel
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 917283297
noncomputable def c667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33c0ccc33f3cbf3233cbc0ecccb0c10ccbc0c00c0c0c0304f32
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c667t⟩
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  decide +kernel
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 1045355297
noncomputable def c668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80c10f043cd3fc0c0c00c00f033c0f0c
noncomputable def c668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc333cccf0f3f33bfce3fcbc0efc3b033
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c668t⟩
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tl.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tr.values = true := by
  decide +kernel
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 1045411297
noncomputable def c669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3c300c10f04ff000c0cf00fc0c0c
noncomputable def c669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf033c3cfcce33c8ff2f03bfce
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c669t⟩
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tl.values = true := by
  decide +kernel
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tr.values = true := by
  decide +kernel
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 1045435297
noncomputable def c670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3c300c10f04ff000c0cf00fc0c0c
noncomputable def c670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c0cf0f30fcfcce33c8ff2f03bfce
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c670t⟩
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tl.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tr.values = true := by
  decide +kernel
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 1109283297
noncomputable def c671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033cccfc0e0c3bf0e330433200c0c0c0304cf2
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c671t⟩
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  decide +kernel
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 2517283297
noncomputable def c672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0f3fc0ec0cccf3030433200c0c0c0330cf2
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c672t⟩
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  decide +kernel
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 5077283297
noncomputable def c673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf30f3f033fc380cecccc33233c8c0c00c03300307c0e
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c673t⟩
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  decide +kernel
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 8917283297
noncomputable def c674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e0cc8cf23fc8f0c00c033030300c1
noncomputable def c674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33cf3f33fcf333f33bfcec0cf0f3
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c674t⟩
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tl.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tr.values = true := by
  decide +kernel
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 11477283297
noncomputable def c675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f3f33fcf0f3ff3b03333cfc0e33c8ff203040303030f0c0ccbcce
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c675t⟩
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  decide +kernel
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 21717283297
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20f0433233c8f0c00c03f030300c1
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3f33fcf0f3f33bfcec0cccf3
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 22997283297
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc833233c80c100c0c0c3c303c1
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3f33fcf0f3f33bfcec0cccf3
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 24277283297
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e3338cf20fc8ff23c300c100c0c0c0c30332
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3f3cfccff303cf0f33f3bfcec0cccf3
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 21283337
noncomputable def c679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0e0cc8cf2303003000300c1
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c679t⟩
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  decide +kernel
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 85315357
noncomputable def c680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf2f03800d00c0c0c0304332
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c680t⟩
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  decide +kernel
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 149315357
noncomputable def c681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d00c800dc034c0d00040c100c0c0cf0330c1
noncomputable def c681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c00ccf2f3cbc0eccc8f3230cbc320ccbf32
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c681t⟩
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tl.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tr.values = true := by
  decide +kernel
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 213315357
noncomputable def c682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb00d3037c0d03070c100c0c0cf03000d
noncomputable def c682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00fcf2f0380033ccbf32f0c8332ccc8cf2
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c682t⟩
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tl.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tr.values = true := by
  decide +kernel
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 277315357
noncomputable def c683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf2f03800d00c0c0c0304332
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c683t⟩
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  decide +kernel
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 405315357
noncomputable def c684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf2f03800d00c0c0c0304332
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c684t⟩
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  decide +kernel
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 469315357
noncomputable def c685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3037c01030400df03000100c000c3030c01
noncomputable def c685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cc0ef0380030cc8cf200c8c32f0c800e
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c685t⟩
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tl.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tr.values = true := by
  decide +kernel
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 533315357
noncomputable def c686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003f0380030cc8c32f0c8cf2f03400d3037c0c00c0c0c0304032
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c686t⟩
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  decide +kernel
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 597315357
noncomputable def c687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf2f03800d00c0c0c0304332
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c687t⟩
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  decide +kernel
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 789315357
noncomputable def c688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccf2003bc0e030400d00c0c0c3004332
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c688t⟩
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  decide +kernel
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 853315357
noncomputable def c689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb00d3037c0d03070c100c0c0cf03000d
noncomputable def c689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f3cbc0e00cff320ccb3323cc8cf2
noncomputable def c689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c689tl c689tr
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c689t⟩
theorem c689tl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tl.values = true := by
  decide +kernel
theorem c689tr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tr.values = true := by
  decide +kernel
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c689tl c689tr (by decide +kernel) c689tl_closed c689tr_closed
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 917315357
noncomputable def c690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb00d3037c0d03070c100c0c0cf03000d
noncomputable def c690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300cf03330cfcf23ccbf3233cbc0e
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c690t⟩
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  decide +kernel
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 1045315357
noncomputable def c691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccffce00cff0e3fcbc0ef3383320f0400d3c3003003c0c0c0304cf2
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c691t⟩
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  decide +kernel
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 1109315357
noncomputable def c692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccf2f03800d00c0c0c0304332
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c692t⟩
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  decide +kernel
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 1173315357
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc800d3037c0df03000100c000c30300c1
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033303bc0e00cccf2f0c833203cbcf2
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 1237315357
noncomputable def c694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc33303cffcefc3bcce00ccff20cc8cf203040303030f0c0037c0e
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c694t⟩
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  decide +kernel
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 85355357
noncomputable def c695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf2f03800d00c0c0c0304332
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c695t⟩
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  decide +kernel
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 149355357
noncomputable def c696t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00e0000c03323c0cbf0320c3c8000d000c80001000c0300c003043032
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c696t⟩
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 2) c696t.values = true := by
  decide +kernel
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 213355357
noncomputable def c697t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0380003fc0c803320c3c800320c0c800c1000c0300c00034f032
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c697t⟩
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 2) c697t.values = true := by
  decide +kernel
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 277355357
noncomputable def c698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf2f03800d00c0c0c0304332
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c698t⟩
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  decide +kernel
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 405355357
noncomputable def c699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf2f03800d00c0c0c0304332
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c699t⟩
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  decide +kernel
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 469355357
noncomputable def c700t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00e0000c03323c0cbf0320c3c8000d000c80001000c0300c003043032
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c700t⟩
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 2) c700t.values = true := by
  decide +kernel
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 533355357
noncomputable def c701t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0380003fc0c803320c3c800320c0c800c1000c0300c00034f032
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c701t⟩
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 2) c701t.values = true := by
  decide +kernel
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 597355357
noncomputable def c702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf2f03800d00c0c0c0304332
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c702t⟩
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  decide +kernel
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 725355357
noncomputable def c703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334f0c030400d33c0ff000c0c303cc0c0c
noncomputable def c703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f33bfce00cfc0e0cc8cf23fcbf0e
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c703t⟩
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tl.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tr.values = true := by
  decide +kernel
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 789355357
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccf2003bc0e030400d00c0c0c3004332
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 853355357
noncomputable def c705t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00e000cff03200cc830f2000343032000c0300c00304f032
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c705t⟩
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 2) c705t.values = true := by
  decide +kernel
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 917355357
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf033fc0ccf00e000cc3033000340332000c0300c0030430f2
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 2) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 1045355357
noncomputable def c707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f33bfcef038cf23fcbf0e00340c10f04c0c00c00f03c30332
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c707t⟩
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  decide +kernel
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 1109355357
noncomputable def c708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccf2f03800d00c0c0c0304332
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c708t⟩
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  decide +kernel
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 1173355357
noncomputable def c709t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc300e3c03800f2fc0c803320c3c8303200034003200004003000030300c00304f032
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c709t⟩
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 2) c709t.values = true := by
  decide +kernel
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 1237355357
noncomputable def c710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f300cc0f3f33bc0efc3bfce33c800d0cc8f0c00c0c0c0304ff2
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c710t⟩
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  decide +kernel
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 85395357
noncomputable def c711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04f0c0304cc1c3c33f000c3030ccc0c0c
noncomputable def c711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0fcceff38c03f03830e0cc8cf23fcbf0e
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c711t⟩
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tl.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tr.values = true := by
  decide +kernel
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 149395357
noncomputable def c712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03f038c030cc8c32f0c8cf230f40c100f7c0c00c0c0cc007c3d
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c712t⟩
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  decide +kernel
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 213395357
noncomputable def c713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb03d30f7c3d03070c100c0c0cf03003d
noncomputable def c713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fcf2f038c033ccbf32f0c8332ccc8cf2
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c713t⟩
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  decide +kernel
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 277395357
noncomputable def c714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb03d30f7c3d03070c100c0c0cf03003d
noncomputable def c714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03000f003300fcf23ccbf3233cbc0e
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c714t⟩
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tl.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tr.values = true := by
  decide +kernel
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 405395357
noncomputable def c715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40c100f7c0c00c000c3030001
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc0e300c33200c8c32f0c8cf2
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c715t⟩
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 469395357
noncomputable def c716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300ccf2f03803d00c0c0c0304332
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c716t⟩
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  decide +kernel
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 533395357
noncomputable def c717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0333c800ef03803d00c0c0c0304332
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c717t⟩
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  decide +kernel
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 789395357
noncomputable def c718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df0040c100f7c0c00c000c3030001
noncomputable def c718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33303bc0e30cc33200c8c32f0c8cf2
noncomputable def c718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c718tl c718tr
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c718t⟩
theorem c718tl_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tl.values = true := by
  decide +kernel
theorem c718tr_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tr.values = true := by
  decide +kernel
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c718tl c718tr (by decide +kernel) c718tl_closed c718tr_closed
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 853395357
noncomputable def c719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cccf2f0c8332f03803d30f7c0c00c0c0c0307c3d
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c719t⟩
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  decide +kernel
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 917395357
noncomputable def c720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc330cc8cf2f03803d30f7c0c00c0c0c0307c3d
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c720t⟩
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  decide +kernel
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 1045395357
noncomputable def c721tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f30cccf3303cc3c33f0c00c0c0cf0300cc
noncomputable def c721tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320cf4f3dfcf4c3d0c040c100f7c3d
noncomputable def c721tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c721tll c721tlr
noncomputable def c721trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc38ff2ffcbc0efcc8cf2f0c83323ccbcf2
noncomputable def c721trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccf33ff38c33f0cff33
noncomputable def c721tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c721trl c721trr
noncomputable def c721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c721tl c721tr
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c721t⟩
theorem c721tll_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tll.values = true := by
  decide +kernel
theorem c721tlr_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tlr.values = true := by
  decide +kernel
theorem c721tl_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c721tll c721tlr (by decide +kernel) c721tll_closed c721tlr_closed
theorem c721trl_closed : every (GhostNGram.checkLocal c721M c721S 1) c721trl.values = true := by
  decide +kernel
theorem c721trr_closed : every (GhostNGram.checkLocal c721M c721S 1) c721trr.values = true := by
  decide +kernel
theorem c721tr_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c721trl c721trr (by decide +kernel) c721trl_closed c721trr_closed
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c721tl c721tr (by decide +kernel) c721tl_closed c721tr_closed
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 1173395357
noncomputable def c722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccf33f03bf0e033803d0cc8c0c00c03300304cf2
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c722t⟩
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  decide +kernel
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 85435357
noncomputable def c723t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03800c300cc8f032fc0c830f2000c800c1000f4300c000c0000c000043032
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c723t⟩
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 2) c723t.values = true := by
  decide +kernel
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 149435357
noncomputable def c724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccf2f03803d00c0c0c0304332
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c724t⟩
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  decide +kernel
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 213435357
noncomputable def c725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333c800ef03803d00c0c0c0304332
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c725t⟩
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  decide +kernel
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 405435357
noncomputable def c726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccf2f03bf0e030403d00c03303030332
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c726t⟩
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  decide +kernel
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 533435357
noncomputable def c727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccf2f03803d00c0c0c0304332
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c727t⟩
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  decide +kernel
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 597435357
noncomputable def c728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303030fc0efc3800300f433200c0c0c0304cf2
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c728t⟩
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  decide +kernel
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 725435357
noncomputable def c729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccf2f03803d00c0c0c0304332
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c729t⟩
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  decide +kernel
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 853435357
noncomputable def c730t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf30c038f00e00cc8f032fc0c830f2000c800c1000f4300c000c0000c000043032
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c730t⟩
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 2) c730t.values = true := by
  decide +kernel
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 1045435357
noncomputable def c731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f33bfcef038cf23fcbf0e00f40c10f04c0c00c03f03c30332
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c731t⟩
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  decide +kernel
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 1109435357
noncomputable def c732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff380f3fc38ff2f03bcce0cc83c100f4f0c00c0c0c0304cf2
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c732t⟩
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  decide +kernel
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 1237435357
noncomputable def c733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f3f33bc0efc3bfce33c803d0cc8f0c00c0c0c0304ff2
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c733t⟩
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  decide +kernel
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 21283377
noncomputable def c734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0e33c800e03040303030332
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c734t⟩
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  decide +kernel
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 1301283397
noncomputable def c735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf33cbc0e03040303030332
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c735t⟩
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  decide +kernel
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 2581283397
noncomputable def c736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f33cbc320ccbc0e00cb0010307c0c00c0c0c0004c32
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c736t⟩
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  decide +kernel
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 3861283397
noncomputable def c737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb03230cbc3203070c100c0c0cf030032
noncomputable def c737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f003f00f303fcf23ccbf3233cbc0e
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c737t⟩
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tl.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tr.values = true := by
  decide +kernel
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 5205283397
noncomputable def c738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0e000c33200c0c0c0304cf2
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c738t⟩
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  decide +kernel
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 5269283397
noncomputable def c739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320cc8032c0c8c3200040c100c0c0cf0330c1
noncomputable def c739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03f003003f00ff3cbc0e3ccbf3233c8003
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c739t⟩
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tl.values = true := by
  decide +kernel
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tr.values = true := by
  decide +kernel
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 5333283397
noncomputable def c740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8c32f0c833203070c100c0c0cf030032
noncomputable def c740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00fc03cc0ff038003fcc8cf2f3cb003
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c740t⟩
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tl.values = true := by
  decide +kernel
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tr.values = true := by
  decide +kernel
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 5525283397
noncomputable def c741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0e000c33200c0c0c0304cf2
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c741t⟩
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  decide +kernel
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 5589283397
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbc010304032f03000100c000c3030c01
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03f003003cc0f303bc0e0cc8cf20038003
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 5653283397
noncomputable def c743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f000ccf2f03b003f0c803230cbc0c00c0c0c0304332
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c743t⟩
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  decide +kernel
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 5909283397
noncomputable def c744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00ef038033030433200c0c0c3004cf2
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c744t⟩
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  decide +kernel
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 6165283397
noncomputable def c745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0330ccfccef03bf0eff38cf20f043323c3003003c0c0c0304ff2
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c745t⟩
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  decide +kernel
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 6229283397
noncomputable def c746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0e00cc33200c0c0c0304cf2
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c746t⟩
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  decide +kernel
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 6293283397
noncomputable def c747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003ccf2303bc0e030433200c000c30300f2
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c747t⟩
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  decide +kernel
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 7701283397
noncomputable def c748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf33cbc0e03040303030332
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c748t⟩
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  decide +kernel
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 8981283397
noncomputable def c749t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c038000ffc0c803320c3c800320c0c80001000c0300c00304f032
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c749t⟩
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 2) c749t.values = true := by
  decide +kernel
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 10261283397
noncomputable def c750t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00e0003ff03200cc830f2000c83032000c0300c00304f032
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c750t⟩
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 2) c750t.values = true := by
  decide +kernel
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 11605283397
noncomputable def c751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0e000c33200c0c0c0304cf2
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c751t⟩
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  decide +kernel
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 11925283397
noncomputable def c752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0e000c33200c0c0c0304cf2
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c752t⟩
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  decide +kernel
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 11989283397
noncomputable def c753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0ff03833233c800330c80c100cbc0c00c0c0c0007c32
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c753t⟩
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  decide +kernel
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 12053283397
noncomputable def c754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f000ccf2f03800ff0c803230cbc0c00c0c0c0304332
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c754t⟩
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  decide +kernel
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 12309283397
noncomputable def c755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00ef038033030433200c0c0c3004cf2
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c755t⟩
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  decide +kernel
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 12565283397
noncomputable def c756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff38033fc38ff2f03bcce0cc80c10f04c0c00c00f03c30cf2
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c756t⟩
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  decide +kernel
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 12629283397
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0e00cc33200c0c0c0304cf2
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 12693283397
noncomputable def c758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003ccf2303bc0e030433200c000c30300f2
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c758t⟩
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  decide +kernel
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 14101299397
noncomputable def c759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd033400dc0370cd0307c0c0007c3000c0c3030330c1
noncomputable def c759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f00ffcf2f03b03ffccb3323ccbc32c0c8c320cc8cf2
noncomputable def c759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c759tl c759tr
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c759t⟩
theorem c759tl_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tl.values = true := by
  decide +kernel
theorem c759tr_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tr.values = true := by
  decide +kernel
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c759tl c759tr (by decide +kernel) c759tl_closed c759tr_closed
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 14101307397
noncomputable def c760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccf2003bc0e03040cd00c0c303030332
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c760t⟩
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  decide +kernel
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 14101315397
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0cc8cf2f0380c100c0c3030300cd
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 14101331397
noncomputable def c762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3803f0cc8cf2f038c0c030433000c0c303cc00cd
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c762t⟩
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  decide +kernel
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 14101339397
noncomputable def c763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3430d3c34c0d030400df0340013033c0c3cc003030c3c30fcc0301
noncomputable def c763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3ff038cf2f3cbf0e3ccbc320cc80323337ccd30cbf32
noncomputable def c763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c763tl c763tr
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c763t⟩
theorem c763tl_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tl.values = true := by
  decide +kernel
theorem c763tr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tr.values = true := by
  decide +kernel
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c763tl c763tr (by decide +kernel) c763tl_closed c763tr_closed
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 14101347397
noncomputable def c764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0cc8cf2f0380c100c0c3030300cd
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c764t⟩
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  decide +kernel
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 14101371397
noncomputable def c765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0cc8cf2f0380c100c0c3030300fd
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c765t⟩
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  decide +kernel
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 14101395397
noncomputable def c766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f33cbcfd0ccbc0e03f7c0c0307c3000c0c303030cfd
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c766t⟩
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  decide +kernel
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 14101411397
noncomputable def c767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04f0c03043f000c0c303cc0c0c
noncomputable def c767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcceff3bc0e0cc8cf23fcbf0e
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c767t⟩
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tl.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tr.values = true := by
  decide +kernel
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 14101419397
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcceff3bc0e33c8ff2fc380fd03043c1303003030c0f303c30332
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 15381283397
noncomputable def c769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33c800ef0380c100c0c0c3004332
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c769t⟩
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  decide +kernel
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 16661283397
noncomputable def c770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f33cbc0e00fcc32f0cbc0c00c0c0c0304332
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c770t⟩
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  decide +kernel
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 18005283397
noncomputable def c771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04f0c0304cc1c3c33f000c3030ccc0c0c
noncomputable def c771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffce300cf030c3bf0e33c8ff2f03bcce
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c771t⟩
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tl.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tr.values = true := by
  decide +kernel
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 18069283397
noncomputable def c772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f300ccf2f03bc03f0c80c130cbc0c00c0c0cc004332
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c772t⟩
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  decide +kernel
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 18133283397
noncomputable def c773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8c32f0c833203070c100c0c0cf033032
noncomputable def c773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc03fc0fcc3ff038c03fcc8cf2f3cbc03
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c773t⟩
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tl.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tr.values = true := by
  decide +kernel
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 18325283397
noncomputable def c774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0e000cc03030433200c000c3030cf2
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c774t⟩
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  decide +kernel
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 18453283397
noncomputable def c775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f003bc0e300c33200c0c0c0304cf2
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c775t⟩
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  decide +kernel
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 18709283397
noncomputable def c776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cc03ff03800e30380330ccbc010304c0c00c000c3004cf2
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c776t⟩
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  decide +kernel
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 18965283397
noncomputable def c777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203043c10cc8f0c00c00f030300cc
noncomputable def c777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3333ccffcef03bf0ef338c33
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c777t⟩
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tl.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tr.values = true := by
  decide +kernel
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 19093283397
noncomputable def c778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc03ffc380ce30cc33233c8c0c00c03300307c0e
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c778t⟩
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  decide +kernel
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 20501283397
noncomputable def c779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3803ffc38ff2f03bcce0cc80c10f04c0c00c00f03c30cf2
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c779t⟩
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  decide +kernel
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 21781283397
noncomputable def c780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f33cbc0e03040303030332
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c780t⟩
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  decide +kernel
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 23125283397
noncomputable def c781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fccf2303bc0e030433200c000c30300f2
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c781t⟩
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  decide +kernel
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 23189283397
noncomputable def c782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33230cbc3203040010c040323c33c0c0c3000c00c03303033f0c
noncomputable def c782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3ff3380ce33380033c38c0ef038cf2fcc80f2f3cbf0e
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c782t⟩
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tl.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tr.values = true := by
  decide +kernel
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 23253283397
noncomputable def c783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc8f3230c80c100cbc323c33c0c0c3000c00c03303033f0c
noncomputable def c783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f000cccef33803ffc3bc0e3c3bcf203c8cf230380ce
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c783t⟩
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tl.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tr.values = true := by
  decide +kernel
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 23317283397
noncomputable def c784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fccf2303bc0e030433200c000c30300f2
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c784t⟩
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  decide +kernel
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 23445283397
noncomputable def c785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fccf2303bc0e030433200c000c30300f2
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c785t⟩
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  decide +kernel
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 23509283397
noncomputable def c786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf32f0c833200c80010304c323c33c0c0c3000c00c03303033f0c
noncomputable def c786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f000cccef33803ffc3bc0e3c3bcf203c8cf230380ce
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c786t⟩
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tl.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tr.values = true := by
  decide +kernel
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 23573283397
noncomputable def c787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc8f3230c80c100cbc323c33c0c0c3000c00c03303033f0c
noncomputable def c787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f000cccef33803ffc3bc0e3c3bcf203c8cf230380ce
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c787t⟩
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tl.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tr.values = true := by
  decide +kernel
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 23637283397
noncomputable def c788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fccf2303bc0e030433200c000c30300f2
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c788t⟩
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  decide +kernel
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 23829283397
noncomputable def c789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fcc0e33c800ef0380c10cc8c0c00c000c30040f2
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c789t⟩
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  decide +kernel
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 23893283397
noncomputable def c790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf32f0c80c130c83323c33c0c0c3000c00c03303033f0c
noncomputable def c790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc033333bcce00fcf0efc38c0e33cbcf2f0380ce
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c790t⟩
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tl.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tr.values = true := by
  decide +kernel
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 23957283397
noncomputable def c791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303bc0e03c80c10cc8cf23c33c0c0c3000c00c03303033f0c
noncomputable def c791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fff3f00fff33f3ccc3ff0cc03330ccccefc380cef338f33
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c791t⟩
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tl.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tr.values = true := by
  decide +kernel
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 24085283397
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf203043c10cc8c0c00c00f00030f0c
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33bfce00ccf0e3fc8c0ef03bf0e
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 24149283397
noncomputable def c793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fccf2303bc0e030433200c000c30300f2
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c793t⟩
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  decide +kernel
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 24213283397
noncomputable def c794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fccf2303bc0e030433200c000c30300f2
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c794t⟩
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  decide +kernel
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 24277283397
noncomputable def c795tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20cc80f233c8f0c00c000c30300c1
noncomputable def c795tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00cc0f30fcfccef038f0efc3bfce
noncomputable def c795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c795tl c795tr
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c795t⟩
theorem c795tl_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tl.values = true := by
  decide +kernel
theorem c795tr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tr.values = true := by
  decide +kernel
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c795tl c795tr (by decide +kernel) c795tl_closed c795tr_closed
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 24405283397
noncomputable def c796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0e000c0c3030433200c000c3030cf2
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c796t⟩
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  decide +kernel
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 24533283397
noncomputable def c797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f003bc0e030c33200c0c0c0304cf2
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c797t⟩
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  decide +kernel
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 24725283397
noncomputable def c798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0efc380c3030433200c03303030cf2
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c798t⟩
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  decide +kernel
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 24789283397
noncomputable def c799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc8cf2f3c8f32f0c8332fcc80320c040c13c300303033c0cfc30c32
noncomputable def c799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff00fc0c30f0fccef03bf0eff38c3f
noncomputable def c799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c799tl c799tr
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c799t⟩
theorem c799tl_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tl.values = true := by
  decide +kernel
theorem c799tr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tr.values = true := by
  decide +kernel
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c799tl c799tr (by decide +kernel) c799tl_closed c799tr_closed
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 24853283397
noncomputable def c800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0e030c33200c0c0c0304cf2
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c800t⟩
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  decide +kernel
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 25045283397
noncomputable def c801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0e03cc33200c0c0c0304cf2
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c801t⟩
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  decide +kernel
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 25365283397
noncomputable def c802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff380f3fc38ff2f03bcce0cc80c10f04c0c00c03f03c30cf2
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c802t⟩
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  decide +kernel
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 25429283397
noncomputable def c803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc03ff33bc0efc3bfce33c83c10cc8f0c00c0c0c0304ff2
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c803t⟩
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  decide +kernel
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 25493283397
noncomputable def c804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c833203c830c00c000c30300c1
noncomputable def c804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03303cff0e303bc0e3c38cce
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c804t⟩
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tl.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tr.values = true := by
  decide +kernel
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 2581315437
noncomputable def c805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0c13337ccdf0f000100c3c3030f00c1
noncomputable def c805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03ccf2f3cbc0eccc8f3230cbc320ccbf32
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c805t⟩
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tl.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tr.values = true := by
  decide +kernel
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 15381315437
noncomputable def c806tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cfcc003cc0f3c3000c303030c0f30
noncomputable def c806tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc337cc103370c13004f010304cc1
noncomputable def c806tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c806tll c806tlr
noncomputable def c806trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300e33cbcf20038f32f334332cccbf32
noncomputable def c806trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccff03f0cfff0e0c3b30e3c3803f
noncomputable def c806tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c806trl c806trr
noncomputable def c806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c806tl c806tr
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c806t⟩
theorem c806tll_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tll.values = true := by
  decide +kernel
theorem c806tlr_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tlr.values = true := by
  decide +kernel
theorem c806tl_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c806tll c806tlr (by decide +kernel) c806tll_closed c806tlr_closed
theorem c806trl_closed : every (GhostNGram.checkLocal c806M c806S 1) c806trl.values = true := by
  decide +kernel
theorem c806trr_closed : every (GhostNGram.checkLocal c806M c806S 1) c806trr.values = true := by
  decide +kernel
theorem c806tr_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c806trl c806trr (by decide +kernel) c806trl_closed c806trr_closed
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c806tl c806tr (by decide +kernel) c806tl_closed c806tr_closed
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 1301355437
noncomputable def c807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1ffc0c3c3cf3cf000c3c3003c03f0
noncomputable def c807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff03bcceff38cf23334fcd0cc8ff2
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c807t⟩
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tl.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tr.values = true := by
  decide +kernel
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 2581355437
noncomputable def c808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0cc8cf2f0380c100c3c3030f0ccd
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c808t⟩
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  decide +kernel
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 7701355437
noncomputable def c809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0e0c3c33233cbc0e30f00c100c3c30fcc0ccd
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c809t⟩
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  decide +kernel
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 8981355437
noncomputable def c810tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3d2549353b7375524f400052542010000000c8040005d54201000f75524d400380088b43b7200222f1b988000ba0000000006000788000ba07e620002e832fc80088bc
noncomputable def c810tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3d2546923b72005dea8003800369200012a10e08076800040e000f7551a4b2fc801754500000190e0800380175453b7349524f72fcd25493d3b72005d5140002a84382
noncomputable def c810tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3503851653437) c810tll c810tlr
noncomputable def c810trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b97ca92cd27e5f2a4b349f97aa92cd201daaa4b349b97aa92cd201db2a4b34807682eacd26e5e0bab348edcd2547ca3b737551f2b2fcdd547cacbf34951f29f9782eacd2
noncomputable def c810trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b97ca92a677e5f2a4a99df97aa92a6701daaa4a99db97aa92a6701db2a4a99c07682eaa676e5e0baa99c0002a92a1f7e5e000117800002eaa1f00012a4a87df9782eaa67
noncomputable def c810tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1896093844574) c810trl c810trr
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3503753885610) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x2f4952eaa4a9255240ba80018000), (unpackWindows 7 3 5 0x197e4edcbf2f6e5e03b40038000), c810t⟩
theorem c810tll_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tll.values = true := by
  decide +kernel
theorem c810tlr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tlr.values = true := by
  decide +kernel
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3503851653437) c810tll c810tlr (by decide +kernel) c810tll_closed c810tlr_closed
theorem c810trl_closed : every (GhostNGram.checkLocal c810M c810S 2) c810trl.values = true := by
  decide +kernel
theorem c810trr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810trr.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1896093844574) c810trl c810trr (by decide +kernel) c810trl_closed c810trr_closed
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 2) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3503753885610) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 10261355437
noncomputable def c811tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cd030c8f03c0030430cd3f0c3fc30000c0f030fc0c0303c
noncomputable def c811tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3cfc0eff038030f3c03bf00e0ccc830f23c3c80c0e
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c811t⟩
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tl.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tr.values = true := by
  decide +kernel
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 2) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 15381355437
noncomputable def c812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0e0cffc0e0cc8cf20c380c13307f3000c3c3030f0ccd
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c812t⟩
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  decide +kernel
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 16661355437
noncomputable def c813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0cc8cf2f0380c100c3c3030f0ccd
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c813t⟩
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  decide +kernel
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 20501355437
noncomputable def c814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04c3c3cf00c103c3cf000c3c30fcc3ff0
noncomputable def c814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc3bcceff38ff23f3433233cbc0e
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c814t⟩
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tl.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tr.values = true := by
  decide +kernel
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 21781355437
noncomputable def c815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0e0cfc33233cbc0e30f00c100c3c30fcc0ccd
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c815t⟩
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  decide +kernel
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 2581395437
noncomputable def c816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03bc0f0cc8c32f0c8cf233f70010304c3c00c3c30f0f3cfd
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c816t⟩
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  decide +kernel
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 15381395437
noncomputable def c817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307c3cf00403c00c0c30f0c0c3c
noncomputable def c817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc0e30fccf233f7cfd0cc8c0e
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c817t⟩
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tl.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tr.values = true := by
  decide +kernel
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 1301435437
noncomputable def c818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c33233cbc0e03f00c100c3c3030f0cfd
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c818t⟩
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  decide +kernel
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 3861435437
noncomputable def c819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce0f3fc0e0cc8cf2fc38c3c030433000c3c30fcc0cfd
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c819t⟩
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  decide +kernel
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 7701435437
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1ffc0c3c3cf3f3000c3c300cc3cf0
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc3bcceff38ff23ff433233cbc0e
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 10261435437
noncomputable def c821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcceff38ff20cc8cf2f038cfd3cf00c1ffc0030f0c3cf030f0ffd
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c821t⟩
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  decide +kernel
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 14101435437
noncomputable def c822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33cbcfd0ccbc0e0304cfcf3f0c3c00c3c30f0f0cfd
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c822t⟩
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  decide +kernel
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 15381435437
noncomputable def c823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0cc8cf2f0380c100c3c3030f0cfd
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c823t⟩
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  decide +kernel
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 20501435437
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c130f0f3c03043f000c3c30f3c3ff0
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffcceff38ff23ff433233cbc0e
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 21781435437
noncomputable def c825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04f3c0307ff000c3c30f3c0c3c
noncomputable def c825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffcceff38ff23ff433233cbc0e
noncomputable def c825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c825tl c825tr
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c825t⟩
theorem c825tl_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tl.values = true := by
  decide +kernel
theorem c825tr_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tr.values = true := by
  decide +kernel
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c825tl c825tr (by decide +kernel) c825tl_closed c825tr_closed
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 21283457
noncomputable def c826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef03833233c800e3007c0100c003c30f00c1
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c826t⟩
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  decide +kernel
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
