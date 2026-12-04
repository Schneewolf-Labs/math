import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part171
noncomputable def c965M : Machine 4 := unpackMachine4 1301445577
noncomputable def c965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c3c3cf00f1ccc30f000c30300cc003c
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f033bcce303cf0e03c8c0ef03bf0e
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c965t⟩
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tl.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 2645445577
noncomputable def c966tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d53800a8e4756e002a3900772a328d43edca8ca3537b72a328d40000002a250fb7014c8d400000000602a740000180add000006037b7014c8d4
noncomputable def c966tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa9f20001438eea800038200000544e08002800050ededc002aac4fb70151ac9754e000f285d5b8003ca101dc0002aa77b70151ac9
noncomputable def c966tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c966tll c966tlr
noncomputable def c966trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdef719476e8003c651dba01f719476e8fbdc651dba01f6a6476e8fbda991dba3baa054647b6ea815191edbaa0002eab7bda991dba
noncomputable def c966trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdef6a8c9d1f7bd814c74701f6a8c9d1cfbdaa32747756e000100c003800a7473baa054657b6ea815195e754e000100cfbd814c747
noncomputable def c966tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3773799900742) c966trl c966trr
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2988357715214) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2a3202a205300050000), (unpackWindows 12 3 5 0xdef67dec07dbab7dbaa77577b71f6e01dcea9c0038000), c966t⟩
theorem c966tll_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tll.values = true := by
  decide +kernel
theorem c966tlr_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tlr.values = true := by
  decide +kernel
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c966tll c966tlr (by decide +kernel) c966tll_closed c966tlr_closed
theorem c966trl_closed : every (GhostNGram.checkLocal c966M c966S 2) c966trl.values = true := by
  decide +kernel
theorem c966trr_closed : every (GhostNGram.checkLocal c966M c966S 2) c966trr.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3773799900742) c966trl c966trr (by decide +kernel) c966trl_closed c966trr_closed
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 2) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2988357715214) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 3093445577
noncomputable def c967tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2f00c400f1cc0cbc03c000c0003c300f0c031
noncomputable def c967tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00f3c00c300f3c03c300ecc3c8f0f2fc3cb300e
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c967t⟩
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 2) c967tl.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 2) c967tr.values = true := by
  decide +kernel
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 2) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 3733445577
noncomputable def c968tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c4c33cf0cf3c03c000c0003c300f0033c
noncomputable def c968tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c830f2cc3cb3032003c4c0f1f03c400f2
noncomputable def c968tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245809) c968tll c968tlr
noncomputable def c968tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcc3c330f3cc3cf00f3c0cc300ffc03c30ce0c03b300e3f3c80cf20f3cb3cf2ff3cb30ce
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c968t⟩
theorem c968tll_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tll.values = true := by
  decide +kernel
theorem c968tlr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tlr.values = true := by
  decide +kernel
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245809) c968tll c968tlr (by decide +kernel) c968tll_closed c968tlr_closed
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tr.values = true := by
  decide +kernel
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 2) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 4245445577
noncomputable def c969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f3038cf2f3c8c0303cb0f1c0cb03c00c003c03c70f2
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c969t⟩
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  decide +kernel
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 5077445577
noncomputable def c970tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3c000f0303c030f00330000c0c030330c0c330
noncomputable def c970tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0038c332003c8c0320c3c40cf10f3c4cc32
noncomputable def c970tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c970tll c970tlr
noncomputable def c970trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ce0cc38f30e00338fc0e3c03b0c0e0f03b030e
noncomputable def c970trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3cc0cf3333c300fcf0cf3333cc3cc3c0f
noncomputable def c970tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c970trl c970trr
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c970t⟩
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
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c970trl c970trr (by decide +kernel) c970trl_closed c970trr_closed
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 2) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 5205445577
noncomputable def c971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03cc0e33cbcf2c00f0f103cb03c00c003c03c70f2
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c971t⟩
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  decide +kernel
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 5653445577
noncomputable def c972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f303b003f00cc3200c003c03c40f2
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c972t⟩
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  decide +kernel
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 6229445577
noncomputable def c973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038cf13fc40f230f0f3c00c033000f00f1
noncomputable def c973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fcccf0f3303fcce3c3bf0e033b033
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c973t⟩
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tl.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tr.values = true := by
  decide +kernel
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 14101509577
noncomputable def c974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f3c38c3f3038fcd03c830e03c7ff000f3f3000c3c30f3c0ccd
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c974t⟩
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  decide +kernel
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 14101597577
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcffc003c33f3f3000c3c300cc3cf0
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f38c3f3cfcc0e33f4ffd03c8f0e
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 15445445577
noncomputable def c976tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c00f303c30f333000c30300cc30f0
noncomputable def c976tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf1f3c7c31ccf0f3cfcf3f31
noncomputable def c976tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c976tll c976tlr
noncomputable def c976trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0e303bc0e3c38cf2f0cbf3203cbcf2
noncomputable def c976trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30ffc3f3cfff03333bccef00fcc3
noncomputable def c976tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c976trl c976trr
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c976t⟩
theorem c976tll_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tll.values = true := by
  decide +kernel
theorem c976tlr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tlr.values = true := by
  decide +kernel
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c976tll c976tlr (by decide +kernel) c976tll_closed c976tlr_closed
theorem c976trl_closed : every (GhostNGram.checkLocal c976M c976S 1) c976trl.values = true := by
  decide +kernel
theorem c976trr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976trr.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c976trl c976trr (by decide +kernel) c976trl_closed c976trr_closed
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 15765445577
noncomputable def c977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf2f0cbf3203c7c31fcc7cf13cf3c3c0cf003c00c033030f3f3c
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30fff03f30fc3ff3380ce3338f0e303bc0efc3bc03
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c977t⟩
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  decide +kernel
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 15893445577
noncomputable def c978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf2f0cbf3203c7c31fcc7cf13cf3c3c0cf003c00c033030f3f3c
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30fff03f30fc3ff3380ce3338f0e303bc0efc3bc03
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c978t⟩
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tl.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 16405445577
noncomputable def c979tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcede04b2390003a6b2ebc000feacbaf000076ca894000000006000004bb61800000002a250efc8009a9c
noncomputable def c979tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3bf20000e0b3b78135cc9cedf1f573240778000ca93bf2c8fabb000000032810001db0ca04077cbb6ca9
noncomputable def c979tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3554026506468) c979tll c979tlr
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7e77eac9fdc003f6ca7c77e769ac9fddf93800048301de04d6598077c7d5966000e0029f1f6fcb23e6567e77e647cfb6fc800965600015976c780005951382000a0001438002cbb650e7e769647cf8efcd65ddda
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1381250) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xc8fab2ecbb68faa04d7d5926b2f32296463e6012ced9400280048000), (unpackWindows 6 3 5 0x1f9d9df9cede03bc0038000), c979t⟩
theorem c979tll_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tll.values = true := by
  decide +kernel
theorem c979tlr_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tlr.values = true := by
  decide +kernel
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3554026506468) c979tll c979tlr (by decide +kernel) c979tll_closed c979tlr_closed
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 2) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1381250) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 16533445577
noncomputable def c980tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1de9a46f84efb800038201dec646f84000000328101de0002ea4077d191be101de9a32370077b18c8dc01df4632370000323899c00000000600000000a894000148e267007781348dc
noncomputable def c980tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xec8e1f3c003d2387cf7dce000120cefba68c6463bee04d1918003800a7c73beec631918003d191c3e000e9a470f8efb8009a1e00011c4ce08002800050e000ec6470f8efbd18c646
noncomputable def c980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1381250) c980tl c980tr
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa470c8e009a2691a322c645346518c631800280048000), (unpackWindows 4 3 5 0x3bee03bc0038000), c980t⟩
theorem c980tl_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tl.values = true := by
  decide +kernel
theorem c980tr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tr.values = true := by
  decide +kernel
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 2) c980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1381250) c980tl c980tr (by decide +kernel) c980tl_closed c980tr_closed
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 16725445577
noncomputable def c981tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c00f303c30f333000c30300cc30f0
noncomputable def c981tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7cf13fc40f1ccf0f3cfcf0cf1
noncomputable def c981tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c981tll c981tlr
noncomputable def c981trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcef038f0efc3bcf2fcc80f233c8c0e
noncomputable def c981trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cffcc3f33bc03fc0cc3f
noncomputable def c981tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c981trl c981trr
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c981t⟩
theorem c981tll_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tll.values = true := by
  decide +kernel
theorem c981tlr_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tlr.values = true := by
  decide +kernel
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c981tll c981tlr (by decide +kernel) c981tll_closed c981tlr_closed
theorem c981trl_closed : every (GhostNGram.checkLocal c981M c981S 1) c981trl.values = true := by
  decide +kernel
theorem c981trr_closed : every (GhostNGram.checkLocal c981M c981S 1) c981trr.values = true := by
  decide +kernel
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c981trl c981trr (by decide +kernel) c981trl_closed c981trr_closed
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 17045445577
noncomputable def c982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc80f2fcf00f1f0cbc3c0cf003c00c033030f0f3c
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff30cc3ff0ffccef00c0ce3038f0e333bf03
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c982t⟩
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tl.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 17173445577
noncomputable def c983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2f3cbc32fcf00f1fccbc3c0cf003c00c033030f0f3c
noncomputable def c983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3ffc0fcc3f0fcccef33bf0ef038f0e033bc03
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c983t⟩
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tl.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tr.values = true := by
  decide +kernel
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 17685445577
noncomputable def c984tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc0cf0f3cfcf0c3c00c033000f3c3c
noncomputable def c984tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e03cbcf2ffcbc323ff3ffc03c7f32
noncomputable def c984tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c984tll c984tlr
noncomputable def c984trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f38fceff38cce3c3bf0e033bcce
noncomputable def c984trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3ff3cfff330fcf3f
noncomputable def c984tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c984trl c984trr
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c984t⟩
theorem c984tll_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tll.values = true := by
  decide +kernel
theorem c984tlr_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tlr.values = true := by
  decide +kernel
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c984tll c984tlr (by decide +kernel) c984tll_closed c984tlr_closed
theorem c984trl_closed : every (GhostNGram.checkLocal c984M c984S 1) c984trl.values = true := by
  decide +kernel
theorem c984trr_closed : every (GhostNGram.checkLocal c984M c984S 1) c984trr.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c984trl c984trr (by decide +kernel) c984trl_closed c984trr_closed
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 17813445577
noncomputable def c985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03bff230380f2f0cbf32f3cbf3c0cf0f3c30f00300cc003cf0f00f1
noncomputable def c985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffc3fffccc3f3cfff33ff3bc33f33bf0e0338cce3f3bcf3
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c985t⟩
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tl.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tr.values = true := by
  decide +kernel
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 17877445577
noncomputable def c986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ef3c8c0efcc80f1f0c80f23cf3c3c0cf003c00c033030f3f3c
noncomputable def c986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcffc3f3cfccfff3cfc33fcccccefc380cef338c3f
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c986t⟩
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tl.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tr.values = true := by
  decide +kernel
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 18005445577
noncomputable def c987tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f003cc0f333000c30300cc30f0
noncomputable def c987tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc4cf1f3c7f3c0cf333c3cf00f1
noncomputable def c987tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c987tll c987tlr
noncomputable def c987trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x338f0efc38c0e03c8cf2f3cbc0e
noncomputable def c987trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cffcc3f33bc03fc0cc3f
noncomputable def c987tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c987trl c987trr
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c987t⟩
theorem c987tll_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tll.values = true := by
  decide +kernel
theorem c987tlr_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tlr.values = true := by
  decide +kernel
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c987tll c987tlr (by decide +kernel) c987tll_closed c987tlr_closed
theorem c987trl_closed : every (GhostNGram.checkLocal c987M c987S 1) c987trl.values = true := by
  decide +kernel
theorem c987trr_closed : every (GhostNGram.checkLocal c987M c987S 1) c987trr.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c987trl c987trr (by decide +kernel) c987trl_closed c987trr_closed
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 18325445577
noncomputable def c988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3ff30cc3ff00cf0e033bf0303c8f3c03c403c00c033030f0c0e
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c988t⟩
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  decide +kernel
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 18453445577
noncomputable def c989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f303bc0303c403000f00f2
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c989t⟩
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  decide +kernel
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 18965445577
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cffff330fff330f3bc33f3ccc0e03c40f233f00300cc003c3ff0f0e
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 19093445577
noncomputable def c991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fffccc3ffcccfcef0cfcf33c380f2303833c00c003c03c4cce
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c991t⟩
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  decide +kernel
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 24789445577
noncomputable def c992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3038cf23fc80f100c003c0cc40f2
noncomputable def c992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c992t⟩
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tl.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tr.values = true := by
  decide +kernel
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 150317577
noncomputable def c993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0e0c0c0cd00c003c03c40f2
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c993t⟩
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  decide +kernel
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 150349577
noncomputable def c994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c8c0e03c403000f00fd
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c994t⟩
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  decide +kernel
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 14358245577
noncomputable def c995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c0ff3038f0e0338f3c03c403c00c033030f00f2
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c995t⟩
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  decide +kernel
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 790269577
noncomputable def c996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0fcc0f2003b00e03c40cd00c0c3000f0ccd
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c996t⟩
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  decide +kernel
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 790333577
noncomputable def c997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33383f303c8c0e3c3bf3c03c7c3c00c003c0cf0cfd
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c997t⟩
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  decide +kernel
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 790349577
noncomputable def c998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce0fccf0e303bc0efc380f133f403c00c033030f00f2
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c998t⟩
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  decide +kernel
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 2198245577
noncomputable def c999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c43fccff00fc00c003cc0f30fc
noncomputable def c999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3cc0e33c83f23fc83f3
noncomputable def c999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c999tl c999tr
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c999t⟩
theorem c999tl_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tl.values = true := by
  decide +kernel
theorem c999tr_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tr.values = true := by
  decide +kernel
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c999tl c999tr (by decide +kernel) c999tl_closed c999tr_closed
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 14998245577
noncomputable def c1000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcccff3038f0e333bf3c03c7c3c00c003c0cf00f2
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1000t⟩
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  decide +kernel
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 17558245577
noncomputable def c1001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f333fff0ef038f0e03380f103c803c00c033030f0c0e
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1001t⟩
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  decide +kernel
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 150117597
noncomputable def c1002tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1c600f0de0671803c37810cc00147dce3300051f7008600f0de000387829f310ce1e0a7cc00000000600000000a79400107829f338ce1e0a7cc
noncomputable def c1002tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38ce1e0a63d433800518f4004000a63d003878298f50ce1e0a63d0038786e6c50ce1e1b9b1e3300000a0400000032810010786e6c78ce1e1b9b1
noncomputable def c1002tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1154272461441) c1002tll c1002tlr
noncomputable def c1002trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14f4030001053f88c08980f056e072603c15b99c980f056e4330001e05b8cc0007816e330001ef059828000382000a000143998b8000a1e
noncomputable def c1002trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6719053f9cc000414fe730219053f9cc1c6414fe7302180a3f98c1c6028fe63071803c30ad9c600f0c2b6718000314d9c6028fe63
noncomputable def c1002tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 35970354219) c1002trl c1002trr
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3903588484669) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xa00f03c1400280038000), (unpackWindows 10 3 5 0x38ce219c0039c6610cc338c071804300040000), c1002t⟩
theorem c1002tll_closed : every (GhostNGram.checkLocal c1002M c1002S 2) c1002tll.values = true := by
  decide +kernel
theorem c1002tlr_closed : every (GhostNGram.checkLocal c1002M c1002S 2) c1002tlr.values = true := by
  decide +kernel
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 2) c1002tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1154272461441) c1002tll c1002tlr (by decide +kernel) c1002tll_closed c1002tlr_closed
theorem c1002trl_closed : every (GhostNGram.checkLocal c1002M c1002S 2) c1002trl.values = true := by
  decide +kernel
theorem c1002trr_closed : every (GhostNGram.checkLocal c1002M c1002S 2) c1002trr.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 2) c1002tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 35970354219) c1002trl c1002trr (by decide +kernel) c1002trl_closed c1002trr_closed
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 2) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3903588484669) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 149021597
noncomputable def c1003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c403c00c7cf000c3c30fcc3ff0
noncomputable def c1003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0e3c38c320c34ccd3f34f32
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1003t⟩
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tl.values = true := by
  decide +kernel
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tr.values = true := by
  decide +kernel
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 11667293597
noncomputable def c1004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3033c0fd303830330f00f100c0c3000f003d
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1004t⟩
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  decide +kernel
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 148581597
noncomputable def c1005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0230380f100c003c30c403d
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1005t⟩
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  decide +kernel
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 148277597
noncomputable def c1006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3300cc0230380c300f40f1c3c703c00c003cc0c703d
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1006t⟩
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  decide +kernel
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 148789597
noncomputable def c1007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0e0c0c03d00c003c03c40c2
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1007t⟩
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  decide +kernel
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 2838085597
noncomputable def c1008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc80f10fc4c320cf003100c033000f0331
noncomputable def c1008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cfce030c00f0338cce3fc8c0e3c383ce
noncomputable def c1008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1008tl c1008tr
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1008t⟩
theorem c1008tl_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tl.values = true := by
  decide +kernel
theorem c1008tr_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tr.values = true := by
  decide +kernel
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1008tl c1008tr (by decide +kernel) c1008tl_closed c1008tr_closed
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 15636485597
noncomputable def c1009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e030c0f100c003c30c7c02
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1009t⟩
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  decide +kernel
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 467373597
noncomputable def c1010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330ccce030cc0e0c34cc23c380f1ccf0331c0f003003c003c0cf03f1
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1010t⟩
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  decide +kernel
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 467381597
noncomputable def c1011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330ccc230380c30cc40f100c003cc0f030d
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1011t⟩
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  decide +kernel
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 467389597
noncomputable def c1012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330c0c23308c0e0cc40f100c003cc0f030d
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1012t⟩
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  decide +kernel
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 467397597
noncomputable def c1013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330ccc230380c30cc40f100c003cc0f030d
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1013t⟩
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  decide +kernel
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 467413597
noncomputable def c1014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc33308c0e3c3833103c703c00c003cccf030d
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1014t⟩
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  decide +kernel
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 467429597
noncomputable def c1015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc330380023308f0e03c733c0cc403c00c0330c0f030d
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1015t⟩
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  decide +kernel
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 467469597
noncomputable def c1016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330ccc230380c30cc40f100c003cc0f033d
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1016t⟩
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  decide +kernel
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 467477597
noncomputable def c1017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330ccc230380c30cc40f100c003cc0f033d
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1017t⟩
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  decide +kernel
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 467493597
noncomputable def c1018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330ccce030cc0e0cf4cc23c380f1ccf0331c0f003003c003c0cf03f1
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1018t⟩
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  decide +kernel
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 467501597
noncomputable def c1019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc33308c0e3c3833103c703c00c003cccf033d
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1019t⟩
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  decide +kernel
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 467509597
noncomputable def c1020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc330380c23308f0e03c733c0cc703c00c003c0cf033d
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1020t⟩
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  decide +kernel
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 467517597
noncomputable def c1021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc33308c0e3c3833103c703c00c003cccf033d
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1021t⟩
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  decide +kernel
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 467533597
noncomputable def c1022tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3f1303c403f100cc4033c30cf000f1000f00cf0c33c000f0000c30030c03c0c03c
noncomputable def c1022tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c3cc30030c3ccecf33830c30c338300ecc03830c200c34c30d0f30b30ce
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1022t⟩
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tl.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tr.values = true := by
  decide +kernel
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 467541597
noncomputable def c1023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c700d3cc7f3103c70310cc703c00c003c00c7331
noncomputable def c1023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cc0e030f0c33008cc2cc34f0dfc37cc2
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1023t⟩
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tl.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tr.values = true := by
  decide +kernel
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 467549597
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03430dc3c7f3103c400dccc70310cc703c00c003c00c4f31
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30c0c3f308c0ec30c0c2c3080023c37f0d3008cc2
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 467557597
noncomputable def c1025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c700d3cc7f3103c70310cc703c00c003c00c7331
noncomputable def c1025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3000c0c3c30ccc2f30bf0dcc34f0d3008c0e
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1025t⟩
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tl.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tr.values = true := by
  decide +kernel
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 467573597
noncomputable def c1026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e030ccc2cc340cd303833103c433000c0c3000f300d
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1026t⟩
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  decide +kernel
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 467581597
noncomputable def c1027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303400dc0340f13cc7f31c3c433130c7c3100c403000f303cc0c7331
noncomputable def c1027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30f0c3330cf0ef308c0e030ff02f008f02fc3430dcc34f0d3008cc2
noncomputable def c1027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1027tl c1027tr
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1027t⟩
theorem c1027tl_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tl.values = true := by
  decide +kernel
theorem c1027tr_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tr.values = true := by
  decide +kernel
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1027tl c1027tr (by decide +kernel) c1027tl_closed c1027tr_closed
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 467589597
noncomputable def c1028t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e0030c3002cc00830c200cc400f1000c0003c300c4c00d
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c1028t⟩
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028t.values = true := by
  decide +kernel
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 467597597
noncomputable def c1029t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c3003cc00c300ecc00830c20000cc00d003c4000d300c40030000f0003100cc43002
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c1029t⟩
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029t.values = true := by
  decide +kernel
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 467621597
noncomputable def c1030t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300e0030cf002300f730020c30b303100cc4c031000c0003cf00c400f1
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fc300), c1030t⟩
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030t.values = true := by
  decide +kernel
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 467629597
noncomputable def c1031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f1c0f4f31fcc40f1c0c433100c003cc0f3331
noncomputable def c1031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cc0e030f0c33008cc2ccf4f3dfcf7cc2
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1031t⟩
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tl.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tr.values = true := by
  decide +kernel
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 467637597
noncomputable def c1032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f7f3103c70f10cc733100c003cc0f0f31
noncomputable def c1032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cc03030f0c3330bcc2ccf4f3dfcf4c0e
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1032t⟩
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tl.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tr.values = true := by
  decide +kernel
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 467653597
noncomputable def c1033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f433103c43f13fc003c00c0cf00fc033c
noncomputable def c1033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf0e3338fce3308fc2c3f43fdcff4c0e
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1033t⟩
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tl.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tr.values = true := by
  decide +kernel
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 467669597
noncomputable def c1034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccc230380f100c003c0cc703d
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1034t⟩
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  decide +kernel
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 467677597
noncomputable def c1035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc33308c0e3c3b03d0cf433100c003c03c733d
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1035t⟩
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  decide +kernel
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 467693597
noncomputable def c1036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccc2c038c0e0cc40f100c0c3000f00cd
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1036t⟩
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  decide +kernel
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 467701597
noncomputable def c1037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3700d0c370f1fcc40f1003733100c433100f003030c3c30c0f0f31
noncomputable def c1037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30f0c3330cc0ef30b00e030cc02000b0023337f0d03370cdf334cc2
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1037t⟩
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tl.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tr.values = true := by
  decide +kernel
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 467709597
noncomputable def c1038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e030ccc2003b00e0cc40f100c0c3000f00cd
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1038t⟩
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  decide +kernel
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 467733597
noncomputable def c1039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e030cc0e330b00ecc3833103c433000c0c3000f00cd
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1039t⟩
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  decide +kernel
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 467741597
noncomputable def c1040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccc2c038c0e0cc40f100c0c3000f00cd
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1040t⟩
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  decide +kernel
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 467749597
noncomputable def c1041t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e030c00e0308cc2c0380f1033403c00c0c300cc4302
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1041t⟩
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  decide +kernel
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 467781597
noncomputable def c1042tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc7003c3c0c7f0313c0c3f030000c03030cc0c0003c
noncomputable def c1042tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03d0c0f7303d3c0f400f1f0cc4f331fccc700f1
noncomputable def c1042tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197425) c1042tll c1042tlr
noncomputable def c1042trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c002fc3f40002c000b30fdc03f7c0fd0c3f4f0fd
noncomputable def c1042trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0c30c03800c3c030cc00e0c30b30c2fc30bc00e
noncomputable def c1042tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c1042trl c1042trr
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1042t⟩
theorem c1042tll_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tll.values = true := by
  decide +kernel
theorem c1042tlr_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tlr.values = true := by
  decide +kernel
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197425) c1042tll c1042tlr (by decide +kernel) c1042tll_closed c1042tlr_closed
theorem c1042trl_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042trl.values = true := by
  decide +kernel
theorem c1042trr_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042trr.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c1042trl c1042trr (by decide +kernel) c1042trl_closed c1042trr_closed
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 467789597
noncomputable def c1043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccc2c038c0e0cc40f100c0c3000f00fd
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1043t⟩
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  decide +kernel
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 467813597
noncomputable def c1044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f433103c43f10fc003c00c0c303cc033c
noncomputable def c1044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cccecf38fcecc38f0e3f0b00e303b0ce
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1044t⟩
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tl.values = true := by
  decide +kernel
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tr.values = true := by
  decide +kernel
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 467821597
noncomputable def c1045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33c38cce3038cc2c03b30e0fc433103c403c00c0c300cf00fd
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1045t⟩
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  decide +kernel
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 467829597
noncomputable def c1046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33c380ce30383c2c03b30e03f433103c433000c0c3000f0cc2
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1046t⟩
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  decide +kernel
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 467837597
noncomputable def c1047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33080f103f403c00c0c303cc0331
noncomputable def c1047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ce030cf0ec038c0ecc3b0ce
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1047t⟩
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tl.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tr.values = true := by
  decide +kernel
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 3027845597
noncomputable def c1048tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c730313c0c70031000c0003cc00f03031
noncomputable def c1048tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4f331fccc43331c0cc4c331f0cc73331
noncomputable def c1048tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c1048tll c1048tlr
noncomputable def c1048tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf003fc0c33003f00c3f000c00c33030c300e3c30bf0c20c30830023c00bf002cc308c003
noncomputable def c1048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1048tl c1048tr
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1048t⟩
theorem c1048tll_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tll.values = true := by
  decide +kernel
theorem c1048tlr_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tlr.values = true := by
  decide +kernel
theorem c1048tl_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c1048tll c1048tlr (by decide +kernel) c1048tll_closed c1048tlr_closed
theorem c1048tr_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tr.values = true := by
  decide +kernel
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1048tl c1048tr (by decide +kernel) c1048tl_closed c1048tr_closed
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 4307845597
noncomputable def c1049tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0310c0c730313c0c40031000c0003cc00f30031
noncomputable def c1049tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4f331fccc43331c0cc4c331f0cc73331
noncomputable def c1049tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c1049tll c1049tlr
noncomputable def c1049trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ecc308f0c2fc30bf002c000830023c00830c2
noncomputable def c1049trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf003fc0c33003f00c33000fc0030030cc0c3
noncomputable def c1049tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c1049trl c1049trr
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1049t⟩
theorem c1049tll_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049tll.values = true := by
  decide +kernel
theorem c1049tlr_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049tlr.values = true := by
  decide +kernel
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c1049tll c1049tlr (by decide +kernel) c1049tll_closed c1049tlr_closed
theorem c1049trl_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049trl.values = true := by
  decide +kernel
theorem c1049trr_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049trr.values = true := by
  decide +kernel
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c1049trl c1049trr (by decide +kernel) c1049trl_closed c1049trr_closed
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 15827845597
noncomputable def c1050t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cc03f0c03bf0020c30bc003003c7f03100cc73031000c0003c3c0c4f002
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c1050t⟩
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050t.values = true := by
  decide +kernel
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 17107845597
noncomputable def c1051tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c7f03100cc73031000c0003c0c0c4f031
noncomputable def c1051tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300ffc0030030c300e3c00bf0020c308c003
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c1051t⟩
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tl.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tr.values = true := by
  decide +kernel
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 22227845597
noncomputable def c1052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc203c4cf10fc433c00c003c30f0331
noncomputable def c1052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03fccfcccef038f0efc380c3
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1052t⟩
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tl.values = true := by
  decide +kernel
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tr.values = true := by
  decide +kernel
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 8148965597
noncomputable def c1053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cccf33c8c0e3c3bf3c0cc7c3c00c003c0cf00f1
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1053t⟩
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  decide +kernel
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 10708965597
noncomputable def c1054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cccf303830e3c3833103c7c3c00c003cfcf0cf2
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1054t⟩
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  decide +kernel
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 14548965597
noncomputable def c1055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff33c8c0e030c33100c003cf0f00f1
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1055t⟩
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  decide +kernel
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 17108965597
noncomputable def c1056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fccff303bc0e030c33103c4c3c00c003cf0f0cf2
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1056t⟩
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  decide +kernel
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 20948965597
noncomputable def c1057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0f0ccff3038cf23fc80c30cc43fcfff3c3c00c003cf3f00f1
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1057t⟩
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  decide +kernel
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 23508965597
noncomputable def c1058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc7cfcfff3c3c00c033000f3f3c
noncomputable def c1058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0c333fcf0e33c8ff230383ce
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1058t⟩
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tl.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tr.values = true := by
  decide +kernel
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 24788965597
noncomputable def c1059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff030cff230383c303c7ffc0cc7c3c00c003cf3f0cf2
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1059t⟩
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  decide +kernel
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 469141597
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c7c0d3cc7f3103c7c310cc703c00c003cc0c7331
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc330380c3c30fc3233cbf0dcc34f0d30cbcf2
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 469149597
noncomputable def c1061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03430dc3c7f3103c4c0dccc7c310cc703c00c003c30c4f31
noncomputable def c1061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30c0c3f3c8c0ec30c0f2c3cb0323c37f0df0c8cf2
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1061t⟩
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tl.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tr.values = true := by
  decide +kernel
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 469157597
noncomputable def c1062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c0c3f0c8cf2303833103c4c3100c003cf0c7c0d
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1062t⟩
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  decide +kernel
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 469181597
noncomputable def c1063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30380c3f0cbc0d30c8cf2003433103c403100c003cf0c4c0d
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1063t⟩
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  decide +kernel
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 469189597
noncomputable def c1064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccf230380f100c003c0cc7c0d
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1064t⟩
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  decide +kernel
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 469221597
noncomputable def c1065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc3233c8c0e0cc40f100c003cf0c7c3d
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1065t⟩
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  decide +kernel
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 469229597
noncomputable def c1066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc3233c8c0e0cc40f100c003cf0c7c3d
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1066t⟩
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  decide +kernel
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 469237597
noncomputable def c1067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccf2303bc0303c4c3d00c003c0cc7c3d
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1067t⟩
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  decide +kernel
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 469261597
noncomputable def c1068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3dfcf4cfd0cc40f100c003c0cf03f1
noncomputable def c1068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c38cce3f38ff23ff7ffd33c8c0e
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1068t⟩
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tl.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tr.values = true := by
  decide +kernel
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 469269597
noncomputable def c1069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33380c333c8c0e3c380f1f0f433c00c003c0cc7f3d
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1069t⟩
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  decide +kernel
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 1749285597
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc0ef0380c30cc40f100c003c30f0cf2
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 4309285597
noncomputable def c1071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3033c00e303bc0e0cc40f100c003c30f0cf2
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1071t⟩
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  decide +kernel
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 5589285597
noncomputable def c1072t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c00c30003cf00e0c3c8300e0000cf032003c43032000c40030000f0303c00cc7f032
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1072t⟩
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072t.values = true := by
  decide +kernel
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 8149285597
noncomputable def c1073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3033cf0e303bc0efc3833103c403c00c033030f0cf2
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1073t⟩
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  decide +kernel
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 9429285597
noncomputable def c1074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc0ef0380c30cc40f100c003c30f0cf2
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1074t⟩
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  decide +kernel
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 10709285597
noncomputable def c1075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3033ccf2303bc0e0cc40f100c003c30f0332
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1075t⟩
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  decide +kernel
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 11989285597
noncomputable def c1076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c8c0efccbc323cc8cf203c40310cc4c3c00c003cf0f0c32
noncomputable def c1076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffc3c30f3c3c0cf303c0c3003c0033c3bf0e0c0fc0f
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1076t⟩
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tl.values = true := by
  decide +kernel
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tr.values = true := by
  decide +kernel
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 14549285597
noncomputable def c1077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0ef0380c30cc40f100c003c30f0cf2
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1077t⟩
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  decide +kernel
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 17109285597
noncomputable def c1078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0ef0380c30cc40f100c003c30f0cf2
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1078t⟩
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  decide +kernel
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 20949285597
noncomputable def c1079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c833103c43f130f033c00c03f000f0f3c
noncomputable def c1079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcfceff380c3fc38cce303bc0e3c3bcce
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1079t⟩
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tl.values = true := by
  decide +kernel
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tr.values = true := by
  decide +kernel
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 22229285597
noncomputable def c1080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33380c33c38c0ef03bf0e0fc433103c4c3c00c003c0cf0cf2
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1080t⟩
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  decide +kernel
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 23509285597
noncomputable def c1081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33380c33c38c0ef03bf0e33c833103c4c3c00c003c0cf03f2
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1081t⟩
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  decide +kernel
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 24789285597
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc80f133c8f3c00c003c30f0331
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0c30f0fccef038f0efc3bfce
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 8149445597
noncomputable def c1083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0f033c0c33038f0ef03c33103c403c00c033030f0cf2
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1083t⟩
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  decide +kernel
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 10709445597
noncomputable def c1084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc0e030c0f100c003c0cc4cf2
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1084t⟩
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  decide +kernel
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 20949445597
noncomputable def c1085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c833103c43f10cf0cfc00c03f000f0ffc
noncomputable def c1085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffff3ff3fc3ff3f380c33038f0e333bc3f
noncomputable def c1085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1085tl c1085tr
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1085t⟩
theorem c1085tl_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tl.values = true := by
  decide +kernel
theorem c1085tr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tr.values = true := by
  decide +kernel
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1085tl c1085tr (by decide +kernel) c1085tl_closed c1085tr_closed
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 23509445597
noncomputable def c1086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fff3f3c38cce030c0f133c833c00c003c0cc4c0e
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1086t⟩
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  decide +kernel
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 24789445597
noncomputable def c1087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3c3f0ffcff3038cf23fc833100c003c03c40c3
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1087t⟩
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  decide +kernel
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 470021597
noncomputable def c1088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e030fc32f3f43fd33c80f1f0f7c3100c003c0cc4cfd
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1088t⟩
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  decide +kernel
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 531525597
noncomputable def c1089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30380c303c403000f0302
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1089t⟩
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  decide +kernel
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 532981597
noncomputable def c1090tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcdc0034c00dc03c70031003c4000dc00f0f0f0000f030f0000c0f030cc3c00031
noncomputable def c1090tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0c30030f00c30cccb033230cc8300e0c0c8c3cd0cf3403cd3033430cdc0f340332
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xccc00), c1090t⟩
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090tl.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090tr.values = true := by
  decide +kernel
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 533061597
noncomputable def c1091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30380c3f0cbcfd0ff4332f0f7c3103c4cf000c3c3000f0cfd
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1091t⟩
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  decide +kernel
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 1813125597
noncomputable def c1092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc0ef0380c303c4cf100c003c30f0332
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1092t⟩
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  decide +kernel
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 4373125597
noncomputable def c1093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3033c00e303bc0e03c4cf100c003c30f0332
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1093t⟩
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  decide +kernel
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 5653125597
noncomputable def c1094tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc800f10c3c43031000c0003c0c0f3f031
noncomputable def c1094tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c00c30003cf00efc0c803320c0380003
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1094t⟩
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tl.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tr.values = true := by
  decide +kernel
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 8213125597
noncomputable def c1095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3033cf0e303bc0efc380f133c403c00c033030f0332
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1095t⟩
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  decide +kernel
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 10773125597
noncomputable def c1096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc0ef0380c303c4cf100c003c30f0332
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1096t⟩
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  decide +kernel
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 14613125597
noncomputable def c1097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0ef0380c303c4cf100c003c30f0332
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1097t⟩
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  decide +kernel
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 17173125597
noncomputable def c1098t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0ef0380c303c4cf100c003c30f0332
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1098t⟩
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  decide +kernel
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 18453125597
noncomputable def c1099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0fff03bc03030ccf10cc8c3c00c003c03c4c0e
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1099t⟩
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  decide +kernel
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 21013125597
noncomputable def c1100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c43f130f033c00c03f000f0f3c
noncomputable def c1100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcfceff380c3fc38cce303bc0e3c3bcce
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1100t⟩
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tl.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tr.values = true := by
  decide +kernel
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 22293125597
noncomputable def c1101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33380c33c38c0ef03bf0e0fc40f133c4c3c00c003c0cf0332
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1101t⟩
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  decide +kernel
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 24853125597
noncomputable def c1102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8cf13fc4f3c00c003c30f00f1
noncomputable def c1102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0c30f0fccef038f0efc3bfce
noncomputable def c1102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1102tl c1102tr
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1102t⟩
theorem c1102tl_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tl.values = true := by
  decide +kernel
theorem c1102tr_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tr.values = true := by
  decide +kernel
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1102tl c1102tr (by decide +kernel) c1102tl_closed c1102tr_closed
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 1813285597
noncomputable def c1103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc0ef0380c303c433200c003c30f0cf2
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1103t⟩
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  decide +kernel
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 4373285597
noncomputable def c1104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3033c00e303bc0e03c433200c003c30f0cf2
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1104t⟩
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  decide +kernel
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 5653285597
noncomputable def c1105t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c00c30003cf00e0c3c8300e0000ff0320c0c8f032003c40030000f0303c000c80332
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1105t⟩
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105t.values = true := by
  decide +kernel
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 8213285597
noncomputable def c1106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3033cf0e303bc0efc380f10cc803c00c033030f0cf2
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1106t⟩
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  decide +kernel
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 9493285597
noncomputable def c1107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3033ccf2303bc0e0cc40f100c003c30f0332
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1107t⟩
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107t.values = true := by
  decide +kernel
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 10773285597
noncomputable def c1108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc0ef0380c303c433200c003c30f0cf2
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1108t⟩
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  decide +kernel
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 12053285597
noncomputable def c1109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c8c0efcc83323cc8cf230c80f100c8c3c00c003cf0f3c32
noncomputable def c1109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffc3c30f3c3c0cf303c0c3003c0033c3bf0e0c0fc0f
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1109t⟩
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tl.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tr.values = true := by
  decide +kernel
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 14613285597
noncomputable def c1110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0ef0380c303c433200c003c30f0cf2
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1110t⟩
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  decide +kernel
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 17173285597
noncomputable def c1111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0ef0380c303c433200c003c30f0cf2
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1111t⟩
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  decide +kernel
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 18453285597
noncomputable def c1112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0fff03bc03030c33233c8c3c00c003c03c4c0e
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1112t⟩
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112t.values = true := by
  decide +kernel
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 21013285597
noncomputable def c1113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80f10fc433230f033c00c03f000f0f3c
noncomputable def c1113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcfceff380c3fc38cce303bc0e3c3bcce
noncomputable def c1113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1113tl c1113tr
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1113t⟩
theorem c1113tl_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tl.values = true := by
  decide +kernel
theorem c1113tr_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tr.values = true := by
  decide +kernel
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1113tl c1113tr (by decide +kernel) c1113tl_closed c1113tr_closed
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 22293285597
noncomputable def c1114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33380c33c38c0ef03bf0e0cc80f10fc4c3c00c003c0cf0cf2
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1114t⟩
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  decide +kernel
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 23573285597
noncomputable def c1115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33380c33c38c0ef03bf0e33c80f10cc8c3c00c003c0cf03f2
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1115t⟩
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  decide +kernel
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 24853285597
noncomputable def c1116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc833233c8f3c00c003c30f00f1
noncomputable def c1116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0c30f0fccef038f0efc3bfce
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1116t⟩
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tl.values = true := by
  decide +kernel
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tr.values = true := by
  decide +kernel
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 9685285597
noncomputable def c1117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc0ef0380f30cc40f100c003c30f0cf2
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1117t⟩
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  decide +kernel
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 10963525597
noncomputable def c1118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0e03cc0f100c003c30f0302
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1118t⟩
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  decide +kernel
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 10963845597
noncomputable def c1119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0e03cc0f100c003c30f0302
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1119t⟩
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  decide +kernel
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 10965125597
noncomputable def c1120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc0ef0380f303c4cf100c003c30f0332
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1120t⟩
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120t.values = true := by
  decide +kernel
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 10965285597
noncomputable def c1121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc0ef0380f303c433200c003c30f0cf2
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1121t⟩
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  decide +kernel
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 10965445597
noncomputable def c1122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf33cc0cf3c38c0e0c380f303c4f3cfcf0c3c00c003cf0f0332
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1122t⟩
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  decide +kernel
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 18643269597
noncomputable def c1123tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f003c30f3cf000c3c30fcc3ff0
noncomputable def c1123tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff37ccd3f340f1fcf3cfcfff0ccd
noncomputable def c1123tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1123tll c1123tlr
noncomputable def c1123trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc0f3f3cfc330c38f0efc3bf33
noncomputable def c1123trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffc0fff0fcf3ffcfccff
noncomputable def c1123tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c1123trl c1123trr
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1123t⟩
theorem c1123tll_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tll.values = true := by
  decide +kernel
theorem c1123tlr_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tlr.values = true := by
  decide +kernel
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1123tll c1123tlr (by decide +kernel) c1123tll_closed c1123tlr_closed
theorem c1123trl_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123trl.values = true := by
  decide +kernel
theorem c1123trr_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123trr.values = true := by
  decide +kernel
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c1123trl c1123trr (by decide +kernel) c1123trl_closed c1123trr_closed
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 18643349597
noncomputable def c1124tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cffc003c30f3f3000c3c300cc3cf0
noncomputable def c1124tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd33f7cfd3ff7ffc3cf3f3cf3f00f1
noncomputable def c1124tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c1124tll c1124tlr
noncomputable def c1124trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3fccc0f3f3cffce3c383ce3f3bc33
noncomputable def c1124trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffc0fff0fcf3ffcfccff
noncomputable def c1124tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c1124trl c1124trr
noncomputable def c1124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1124tl c1124tr
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1124t⟩
theorem c1124tll_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tll.values = true := by
  decide +kernel
theorem c1124tlr_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tlr.values = true := by
  decide +kernel
theorem c1124tl_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c1124tll c1124tlr (by decide +kernel) c1124tll_closed c1124tlr_closed
theorem c1124trl_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124trl.values = true := by
  decide +kernel
theorem c1124trr_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124trr.values = true := by
  decide +kernel
theorem c1124tr_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c1124trl c1124trr (by decide +kernel) c1124trl_closed c1124trr_closed
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1124tl c1124tr (by decide +kernel) c1124tl_closed c1124tr_closed
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 12307213597
noncomputable def c1125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0cf303bc0e0ccc0f133c403c00c303030f0c0d
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1125t⟩
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125t.values = true := by
  decide +kernel
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 788181597
noncomputable def c1126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf303ccc02303b0f330340f1c3c703c00c003cc0c7c0d
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1126t⟩
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126t.values = true := by
  decide +kernel
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 788501597
noncomputable def c1127t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf330038300ecc00800cd0c008000e00034c031003c4003c000c03030000c4300d
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1127t⟩
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127t.values = true := by
  decide +kernel
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 789781597
noncomputable def c1128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0d03c70f1c0370fc00c703c00c003c03f3031
noncomputable def c1128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcf30fcf3f303cf0f3f334c323038cf3
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1128t⟩
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tl.values = true := by
  decide +kernel
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tr.values = true := by
  decide +kernel
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 790101597
noncomputable def c1129t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033800f30333730320c03800f10c034003c000c03330300c4030d
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1129t⟩
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129t.values = true := by
  decide +kernel
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 787389597
noncomputable def c1130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f3c008c0ec3cf0f1303703c00c003c03c7c0d
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1130t⟩
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  decide +kernel
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 788189597
noncomputable def c1131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0020038c0e03c4c0d00c0c3000f00cd
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1131t⟩
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131t.values = true := by
  decide +kernel
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 788509597
noncomputable def c1132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3300800e3038c0d00c003c03c7002
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1132t⟩
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  decide +kernel
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 789789597
noncomputable def c1133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03c4c0d3c34ff000c033033c003c
noncomputable def c1133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0ce0f38c0ecccb0f2cfc8f0e
noncomputable def c1133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1133tl c1133tr
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1133t⟩
theorem c1133tl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tl.values = true := by
  decide +kernel
theorem c1133tr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tr.values = true := by
  decide +kernel
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1133tl c1133tr (by decide +kernel) c1133tl_closed c1133tr_closed
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 790109597
noncomputable def c1134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccf0e0f38ff233cb3f2303b3323c3703203c40300cc003c30370f2
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1134t⟩
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  decide +kernel
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 788517597
noncomputable def c1135tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00d003c4300d3c037c03c000c0003c300f33031
noncomputable def c1135tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f30c3cf30f33c3cfc0330c03b300e300cc00f3
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c1135t⟩
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tl.values = true := by
  decide +kernel
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tr.values = true := by
  decide +kernel
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 790117597
noncomputable def c1136tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc37f30d0c037300d0cc37c33ccc0c4033c000c0003c30cf000f1
noncomputable def c1136tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3cffcf3033cc3cf3cf3cc00f3303cf30ce0c03830ce300cfc0f3
noncomputable def c1136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1136tl c1136tr
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1136t⟩
theorem c1136tl_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tl.values = true := by
  decide +kernel
theorem c1136tr_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tr.values = true := by
  decide +kernel
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1136tl c1136tr (by decide +kernel) c1136tl_closed c1136tr_closed
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 789021597
noncomputable def c1137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd00f003103c7cf000c3c30fcc3ff0
noncomputable def c1137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33cc8c0e3c38fcd0c34f0d3334c32
noncomputable def c1137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1137tl c1137tr
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1137t⟩
theorem c1137tl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tl.values = true := by
  decide +kernel
theorem c1137tr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tr.values = true := by
  decide +kernel
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1137tl c1137tr (by decide +kernel) c1137tl_closed c1137tr_closed
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 14867277597
noncomputable def c1138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0ff0cccc0ef0380f330340f133c403c00c0c3030f00cd
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1138t⟩
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  decide +kernel
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 11027293597
noncomputable def c1139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3c3cfcf3cfcf3c3ff000c3c30fcc003c
noncomputable def c1139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cf0e03ccccf3ff4c0e30f4f3d33f430e
noncomputable def c1139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1139tl c1139tr
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1139t⟩
theorem c1139tl_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tl.values = true := by
  decide +kernel
theorem c1139tr_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tr.values = true := by
  decide +kernel
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1139tl c1139tr (by decide +kernel) c1139tl_closed c1139tr_closed
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 23827293597
noncomputable def c1140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff003cf0f3f3cfcc3cf000c3c300cc3ff0
noncomputable def c1140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3ce03cccff3ff4c0e30f4f3d33f4f0e
noncomputable def c1140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1140tl c1140tr
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1140t⟩
theorem c1140tl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tl.values = true := by
  decide +kernel
theorem c1140tr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tr.values = true := by
  decide +kernel
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1140tl c1140tr (by decide +kernel) c1140tl_closed c1140tr_closed
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 788589597
noncomputable def c1141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf3f008c0e03c403000f0c3d
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1141t⟩
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  decide +kernel
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 790189597
noncomputable def c1142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33338fce303bcf2ffc8f0ef0c8c3d3cf433c00c003c03c7f32
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1142t⟩
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  decide +kernel
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 12307357597
noncomputable def c1143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3033cc0ef03833303c4cf100c003c30f0c3d
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1143t⟩
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  decide +kernel
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 3476165597
noncomputable def c1144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f33cc0f3c3cfcf330080f1c3c703c00c003cc0c4c0e
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1144t⟩
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  decide +kernel
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 4755365597
noncomputable def c1145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03ccf303cf0f3f3cf0f1c00b03c00c003c03c4c0e
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1145t⟩
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145t.values = true := by
  decide +kernel
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 4756485597
noncomputable def c1146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0038c0e03cf00200c003c03c4c02
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1146t⟩
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  decide +kernel
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 4757925597
noncomputable def c1147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303c0cf303bc0e03cccf1c0c8c3c00c003c03c400e
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1147t⟩
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  decide +kernel
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 4758085597
noncomputable def c1148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c0f3303cf0e3fc8c0e0f38cf2cccb0f203c40300cc003cc0cb3f2
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1148t⟩
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  decide +kernel
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 14995269597
noncomputable def c1149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03ccc3f0c38fcd3038f0e03c7ff000f3f3000c3c30f3c0ccd
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1149t⟩
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  decide +kernel
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 14995349597
noncomputable def c1150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc0f330fcf0e3ff4c0e0f380f1ffc003cfcc0030f0c0330f3c0cfd
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1150t⟩
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  decide +kernel
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 17556485597
noncomputable def c1151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30380f303c403000f3c02
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1151t⟩
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  decide +kernel
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 17558085597
noncomputable def c1152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03ccc3f3338c0e3c38fcef3cbc32fcc833c00c003c03c7ff2
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1152t⟩
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  decide +kernel
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 1171541597
noncomputable def c1153t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03800f30c00b300200f0800f1000340031000c0003c300c400cd
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c1153t⟩
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153t.values = true := by
  decide +kernel
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 1171549597
noncomputable def c1154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc00e30380cd00c003c03c43c2
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1154t⟩
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  decide +kernel
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part171
