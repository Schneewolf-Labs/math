import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part182
noncomputable def c325M : Machine 4 := unpackMachine4 10045285557
noncomputable def c325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f8cc23f080f100c03fc0cc43f1
noncomputable def c325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3033cffec3f8cfecff8cf3
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c325t⟩
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tl.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tr.values = true := by
  decide +kernel
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 10045285577
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30f8cc20f08fc20cc40f100c03f00ff03f1
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f33fcc0cfcff8ffec3f8cfe0ff8cf3
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 10045285597
noncomputable def c327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e0fc4cc23f0833100c03f00ff00f1
noncomputable def c327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fccff3033cffec3f8cfecff8cf3
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c327t⟩
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tl.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tr.values = true := by
  decide +kernel
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 10109333217
noncomputable def c328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccf33fcf0feccf8f3ecffb03e3308fc203c40300cc03310f34c3e
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c328t⟩
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  decide +kernel
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 10109413217
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e0ff4cc23f080f100c03f00cc43f1
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3033cffec3f8cfecff8cf3
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 10173285217
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c3f33fcf3fec3f83fe33ccc3e3f0b03e33080300cc40f10f080fe
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 10237285217
noncomputable def c331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3ccf3c3fb3fe3fccfc2c0f80f100c03313308c3e
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c331t⟩
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  decide +kernel
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 9085445217
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c31f0c7331
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f00f033cc3ef008cc2f30b003
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 9149445217
noncomputable def c333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccc4f31fcc7c3100c003130c4331
noncomputable def c333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc00f00f033fcc2300bc023308c3e
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c333t⟩
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tl.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tr.values = true := by
  decide +kernel
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 9405509217
noncomputable def c334tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331fcc0c31f0c433000c0c30f0c0f30
noncomputable def c334tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302f334002f0080cd0c34f0dfc34ccd
noncomputable def c334tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c334tll c334tlr
noncomputable def c334trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30033cfbf3e000fc3e330803e30f833e
noncomputable def c334trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333f00fcc0c0c3c30f30f
noncomputable def c334tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c334trl c334trr
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c334t⟩
theorem c334tll_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tll.values = true := by
  decide +kernel
theorem c334tlr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tlr.values = true := by
  decide +kernel
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c334tll c334tlr (by decide +kernel) c334tll_closed c334tlr_closed
theorem c334trl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334trl.values = true := by
  decide +kernel
theorem c334trr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334trr.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c334trl c334trr (by decide +kernel) c334trl_closed c334trr_closed
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 9405517217
noncomputable def c335tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33100c4c31f0c4f3000c0c30f0c3f30
noncomputable def c335tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00bccd30080cd0034c0df034ccd
noncomputable def c335tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c335tll c335tlr
noncomputable def c335trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3c00c303cc0cf3efc08cc230f8003
noncomputable def c335trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf0ffc3c30fc03cc0ff03f30f
noncomputable def c335tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c335trl c335trr
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c335t⟩
theorem c335tll_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tll.values = true := by
  decide +kernel
theorem c335tlr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tlr.values = true := by
  decide +kernel
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c335tll c335tlr (by decide +kernel) c335tll_closed c335tlr_closed
theorem c335trl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335trl.values = true := by
  decide +kernel
theorem c335trr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335trr.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c335trl c335trr (by decide +kernel) c335trl_closed c335trr_closed
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 9405589217
noncomputable def c336tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3103c433130c7c313cc4f30fcc3c3000c0c300cc0031
noncomputable def c336tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330bcc23c0bf02030bcfd30080fd3cf7f3d33f7c02
noncomputable def c336tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c336tll c336tlr
noncomputable def c336trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f3030ff8ffefff80fe33f8c3e3f0bfc23cfbcfe
noncomputable def c336trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3c30fcc3c00f0f0f3c3c03c0cf
noncomputable def c336tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c336trl c336trr
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c336t⟩
theorem c336tll_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tll.values = true := by
  decide +kernel
theorem c336tlr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tlr.values = true := by
  decide +kernel
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c336tll c336tlr (by decide +kernel) c336tll_closed c336tlr_closed
theorem c336trl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336trl.values = true := by
  decide +kernel
theorem c336trr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336trr.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c336trl c336trr (by decide +kernel) c336trl_closed c336trr_closed
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 9405597217
noncomputable def c337tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc4c31f0c43310cc0f3000c0c30f0c3f30
noncomputable def c337tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330bcfdf00bf02fcf40fd03c433d3cf4cfd
noncomputable def c337tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c337tll c337tlr
noncomputable def c337trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0c0c3c30c3c33cfb0033f0bfc230fb303
noncomputable def c337trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccfcc3c0cfc33fccf
noncomputable def c337tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c337trl c337trr
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c337t⟩
theorem c337tll_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tll.values = true := by
  decide +kernel
theorem c337tlr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tlr.values = true := by
  decide +kernel
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c337tll c337tlr (by decide +kernel) c337tll_closed c337tlr_closed
theorem c337trl_closed : every (GhostNGram.checkLocal c337M c337S 1) c337trl.values = true := by
  decide +kernel
theorem c337trr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337trr.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c337trl c337trr (by decide +kernel) c337trl_closed c337trr_closed
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 9597493217
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f0033cf0030c0fbc0033003c000d3c0080331000c03031003c430c2
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 9725461217
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c73313cc7f3130c7c3100c0c3000c4331
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33cc3ec0cf00ff008cc203370cd300bcc2
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 9725477217
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1ccc4f31fcc4c31f0c403100c0c30c0c4331
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33f033003f00f330bcc2c334c02f008c3e
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 9725501217
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4f31fcc40f1f0c433100c0c3030c7331
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc0cf00f033fcc2c337c023308c3e
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 9725517217
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x598fb1d0000c7bec740003ecc5150000000ca04000012c2812c70000ec74003d98f7d8000ec7bdf60003becc7a80000000060238380001802c66000df60003bdef7d8
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28df6647016201da78c00000096170000c7d8e0c0003df63830170000289c0588000c522c700000e0c002800048e016201bed3400280148e1000a00270c8000598a383
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64944925) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xdf67bdec7becc7806f7d9800240018000), (unpackWindows 4 3 5 0x2c7002c40028000), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 2) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64944925) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 9725541217
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4f31fcc40f1f0c433100c0c3030c7331
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f033c03c0cf330bcc203f70fdf008c3e
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 9725549217
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4f31fcc40f1f0c433100c0c3030c7331
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc0cf00f033fcc2c3f7c023308c3e
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 9725557217
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3dc0f4c3dc3c7f3103c403dccc7c310cc7c3000c0c3030c4f31
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cff03c0cfc03cc33f0ccc0f30f8cc2f30bcfdc3f4cfdf00b033
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 9725589217
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdfcc40f1c3c4331ccc4c3100c0c30f0c4f31
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33cc3ec0cf00fcf08fc2330bcc20f0bfc2
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 9789445217
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c31f0c7331
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f00f033cc3ef008cc2f30b033
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 9853445217
noncomputable def c348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c31f0c7331
noncomputable def c348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f00f033cc3ef008cc2f30b033
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c348t⟩
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tl.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tr.values = true := by
  decide +kernel
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 9917445217
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c31f0c7331
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cff0cf00f033f033330bcc230f8c33
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 10045509217
noncomputable def c350tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3103c433130c7c313cc43f03fc0cf000c00f0f3c3ff0
noncomputable def c350tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330bcc2f008302fc08fcdff37f0d0c34f0d0f34002
noncomputable def c350tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c350tll c350tlr
noncomputable def c350trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc33333f8ffe00cc33e3cf8c3eff0803ef0fbf3e
noncomputable def c350trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc33cccff33f00fcc3c3f303cf0f3cfcc0cf
noncomputable def c350tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c350trl c350trr
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c350t⟩
theorem c350tll_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tll.values = true := by
  decide +kernel
theorem c350tlr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tlr.values = true := by
  decide +kernel
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c350tll c350tlr (by decide +kernel) c350tll_closed c350tlr_closed
theorem c350trl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350trl.values = true := by
  decide +kernel
theorem c350trr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350trr.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c350trl c350trr (by decide +kernel) c350trl_closed c350trr_closed
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 10045517217
noncomputable def c351tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc7f3130c7c310cc4ff0ffc0cf000c00f0f3c0031
noncomputable def c351tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc08cc2300bc023c083cd3f34c0d0fc400df037fcd
noncomputable def c351tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c351tll c351tlr
noncomputable def c351trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf3f3c0cc333cccccfe3ff8c3e3f0bfc23cf8033
noncomputable def c351trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3ff0f033f0cf0c3f30fc03cc0ff03cf0f
noncomputable def c351tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c351trl c351trr
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c351t⟩
theorem c351tll_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tll.values = true := by
  decide +kernel
theorem c351tlr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tlr.values = true := by
  decide +kernel
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c351tll c351tlr (by decide +kernel) c351tll_closed c351tlr_closed
theorem c351trl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351trl.values = true := by
  decide +kernel
theorem c351trr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351trr.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c351trl c351trr (by decide +kernel) c351trl_closed c351trr_closed
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 10045589217
noncomputable def c352tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3103c433130c7c313cc4ff0ffc3cf000c0cf00fc0031
noncomputable def c352tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x308cc2f008f02fc08ffdfff7f3d0cf4f3d0ff4c02
noncomputable def c352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c352tll c352tlr
noncomputable def c352trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033ccccffef3f83fefff8f3e03fbfc20f08fc230f8cfe
noncomputable def c352trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3c30fcc3c00f0fcf3f3c03c0cf
noncomputable def c352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c352trl c352trr
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c352t⟩
theorem c352tll_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tll.values = true := by
  decide +kernel
theorem c352tlr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tlr.values = true := by
  decide +kernel
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c352tll c352tlr (by decide +kernel) c352tll_closed c352tlr_closed
theorem c352trl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352trl.values = true := by
  decide +kernel
theorem c352trr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352trr.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c352trl c352trr (by decide +kernel) c352trl_closed c352trr_closed
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 10045597217
noncomputable def c353tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf31fcc4c31f0c43310fc0ff000c0cf0f3c3ff0
noncomputable def c353tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330bffdf00bf02fcf43fd0fc433d3cf4ffd
noncomputable def c353tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c353tll c353tlr
noncomputable def c353trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f30fcf033cccc0f33cf8cfe3f0bfc230f8ffe
noncomputable def c353trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc33cccfc03f30f033fccf
noncomputable def c353tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c353trl c353trr
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c353t⟩
theorem c353tll_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tll.values = true := by
  decide +kernel
theorem c353tlr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tlr.values = true := by
  decide +kernel
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c353tll c353tlr (by decide +kernel) c353tll_closed c353tlr_closed
theorem c353trl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353trl.values = true := by
  decide +kernel
theorem c353trr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353trr.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c353trl c353trr (by decide +kernel) c353trl_closed c353trr_closed
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 10237493217
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f83c3e0c308fc023fc083cc203c340331003c43031000c00c300f0c4f002
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3ccf0f3003ccc0f0033fc3f3f3fccf0f3f30cfcf333f3ccfff3
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 2) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 9789765397
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4c310cc4f310c30f0c00c000c3030031
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf3e00cc00f330bcc2f008f02fc08c3e
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 9021789457
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccffcf80cff0f8cc230f8f3e0c340f133c433c00c03300cc40c2
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 9021829457
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cccf3cf8c3ef0fbf3e0008cf10c3433100c033c03c4cc2
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 9021909457
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccffcf80cff0f8cc230f8f3e0cf40f133c433c00c03300cc40c2
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 9213765497
noncomputable def c359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc0f8c3e330c0f100c033c0cc4cc2
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c359t⟩
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  decide +kernel
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 9086085257
noncomputable def c360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cf80c330f8cc200f833e300833103c430c00c000c00c4f02
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c360t⟩
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  decide +kernel
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 9150093217
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d03c43f100343f000c033003c0331
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3ff80c3033cf3e3f08c3e0cf8cfe
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 9726085257
noncomputable def c362tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf308ccf10c308f0c20ccc400f1000c0330c00cc4c0f1
noncomputable def c362tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333c00cf3033c0ccf0ccfb333e0c0fb303e00cf80cf3
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64706) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c362t⟩
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tl.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tr.values = true := by
  decide +kernel
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 2) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64706) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 9726085277
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0b002300833100c0c0c3c300f1
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3e03ccc3ec308cc200f833e
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 9726085477
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf0cfbcc230f8f3efc080f1f008f3c00c0c3c0cc4cc2
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 9790093217
noncomputable def c365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0d303430d0fc40f133c4ff1cfc30f00fc333000c303003c0331
noncomputable def c365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cf03ccffefff80cf33f8f3efcfbc3e3f08c3e0cfbcfe
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c365t⟩
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tl.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tr.values = true := by
  decide +kernel
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 9022589237
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf10c370f1fcc40f133c4331ccc4c0c00c3030f030f31
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff0f80cfc33ccf2f3c80f23c37f0dc3c8c3e
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 9022637237
noncomputable def c367tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3c3c3f03c3c0ff30f03c3ccf03ccc0fc30f0cc0f030000c3c030f30c3cf30
noncomputable def c367tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc4fff13c3c40331003c4fcf1000c4f30c3fc30f00cf3fc0fff03f0300c31
noncomputable def c367tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c367tll c367tlr
noncomputable def c367trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0f83c3e0f3c83f320c3c8303e0f0c83fcd0c0c83ccd0fc3430cd0cf343332
noncomputable def c367trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3cffcf3c33c0f0f0033cfccf0303ff3feffffbf0fefccfbff3eff3f8030f
noncomputable def c367tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261182) c367trl c367trr
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c367t⟩
theorem c367tll_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tll.values = true := by
  decide +kernel
theorem c367tlr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tlr.values = true := by
  decide +kernel
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c367tll c367tlr (by decide +kernel) c367tll_closed c367tlr_closed
theorem c367trl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367trl.values = true := by
  decide +kernel
theorem c367trr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367trr.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261182) c367trl c367trr (by decide +kernel) c367trl_closed c367trr_closed
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 2) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 9022717237
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc4fff1003c4ff0c00cc4f0f13c033c3f0f3fc3c0f0000c3c030f33c0f30c
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3cffcf3c33ffffe0033c0ccfff3fbf03efc3f83cf20fcf430f20c0fbf3fe
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 2) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 9022597257
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3103c4331ccc4f31c0c4c3100c3c30f033c31
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cc3ec03c0cff0c8cf23337ccd30cbcf2
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 9022637257
noncomputable def c370tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5ab1ef7c0016a01bdf0005ac18f7c0016a37bdf02aba80037c0000000006024538000180016a000249005abe0c7c0
noncomputable def c370tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaf832156b22800381d016a3831724000320c2812d640000a040000003281000004b0a040003e0c281
noncomputable def c370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24358352832) c370tll c370tlr
noncomputable def c370trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2c190ab2000a00012380028009ab22d5601c2ac8002bdef855000b063e1540028def855000ac7be156b228000382
noncomputable def c370trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16a37c18bc00031f06170000f7c185cb590070617000ac7c2ac8002bdf0ab20000002585c0004190617
noncomputable def c370tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 685705906) c370trl c370trr
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778865932373) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1ef831f01be106400383def63de37be0c7806f7c1800240018000), (unpackWindows 6 3 5 0x5a96b22d5759140028000), c370t⟩
theorem c370tll_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tll.values = true := by
  decide +kernel
theorem c370tlr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlr.values = true := by
  decide +kernel
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24358352832) c370tll c370tlr (by decide +kernel) c370tll_closed c370tlr_closed
theorem c370trl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trl.values = true := by
  decide +kernel
theorem c370trr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trr.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 685705906) c370trl c370trr (by decide +kernel) c370trl_closed c370trr_closed
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778865932373) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 9022573277
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccc4f31fcc7c0c00c0c300030331
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cff3c8c3e033f03203370cd00c8cf2
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 9022581277
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c400d3cc7f3103c40310cc7c3000c0c30f033331
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33ccf2f3c8c3ef33703203370cd3334c32
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 9022597277
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f13cc4331ccc7f3130c4031c0c7c3000c0c30f033c31
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33c00ff3c8c3ec03cc32f0cbccdc334ccdc0c8cf2
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 9022613277
noncomputable def c374tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xe98074434017346d2cb26898074434cda746d1a82689d1b46a003a746d1a8005c8000b2c03a601d1a8000051b47149a2601d1a8336380001800000000060268380001809a26000103336980746a0
noncomputable def c374tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x11340e8da4db4d0000e874b9b0003a1d44d0000e8740000170281000145c0a05d340003a1d0000000ca0405c80746d8017346d1b63369d1b44349a2746d10d00e9d1b4434000146d1ae0000368d281
noncomputable def c374tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3533013730356) c374tll c374tlr
noncomputable def c374trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2800bcc2000a0001638002d1b45b644d00000e080028e8da65000ada36994b9b0000382001cda36935d34368da4db4d0da36934b9b0e8da4db4d03a369340070e8da4d44d0da36934b9b368da4d
noncomputable def c374trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x368b8172e6cda36748000000b817b4d0da36749134368d9d274d0da36748007368d9d2001c3a36749d340e8d9d2b4d03a3674ad3400039d244d0000e749d3400039d244d03a36748b9b0e8d9d2
noncomputable def c374tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728284354) c374trl c374trr
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2006838729293) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xa36801d1b468e8d6d16002c0018000), (unpackWindows 11 3 5 0x2e4b9b66d303a7344c0075a6874d089a00028000), c374t⟩
theorem c374tll_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tll.values = true := by
  decide +kernel
theorem c374tlr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tlr.values = true := by
  decide +kernel
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3533013730356) c374tll c374tlr (by decide +kernel) c374tll_closed c374tlr_closed
theorem c374trl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trl.values = true := by
  decide +kernel
theorem c374trr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trr.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728284354) c374trl c374trr (by decide +kernel) c374trl_closed c374trr_closed
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 2) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2006838729293) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 9022621277
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c30f033331
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc3e033ccf203370cdc0cbcf2
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 9022653277
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccc4f31fcc7c0c00c0c303030331
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc3e033ccf203f70fdc0cbcf2
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 9022661277
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4c3d3cc7f3103c7c310cc7c3000c0c30f033331
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33ccf2f3c8c3ef3f703203f70fd33f7c32
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 9022669277
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c30f033331
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc3e033ccf203f70fdc0cbcf2
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 9086565297
noncomputable def c379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf30f8cf2f3cb00303c4f31fcc433100c3c0cccc70f1
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c379t⟩
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  decide +kernel
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 9278565297
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cfc00c0cf30f8cf2f3c800303c4f31fcc433100c3c0cccc70f1
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 9918565297
noncomputable def c381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33fc33033f033f3c8c3e30cf0f1fcc40f1ccc4030f0303313cc4cf2
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c381t⟩
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  decide +kernel
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 10174565297
noncomputable def c382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff3c8c3ec0cc0f100c3c0c0cc4cf2
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c382t⟩
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  decide +kernel
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 9022565337
noncomputable def c383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03c4cf230fbc0c00c000c3030331
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c383t⟩
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  decide +kernel
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 9022637357
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc40f1f333fcc00c7ff0f033f3000c3c30f3c3f0c
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c0cf30f8f3e003cf3233c8fcd3c34ccd30c8ff2
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 9022717357
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccf230f80f100c3c0c0cc4c3d
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 9022565377
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf33c8c3e0cc4030f0300f1
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 9022573397
noncomputable def c387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33c8c3e303c0f100c3c0c0cc400d
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c387t⟩
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  decide +kernel
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 9022613397
noncomputable def c388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33c8c3e303c0f100c3c0c0cc400d
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c388t⟩
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  decide +kernel
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 9022629397
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33103c7f0cf333fcc33c0ff000c0c303cc3c0c
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0f033cc3e3cf8c0f0cc8cf203343cd00c8ff2
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 9022693397
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf433103c43f1fc33ccc00c00f0f033fcc
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f033ccfe3fc8c3e3cf8ffe
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 9022629437
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc4f03c3ccf0ff3cff3c3f3f0000c3f030fc3c3fff0
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c333e0fcf800cf0c3c83cf23c334f3cd3ff34303e
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 2) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 9022597457
noncomputable def c392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03c0cf33cbccdf0c8c3e03c7c310cc7c3c00c3c3030c4ccd
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c392t⟩
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  decide +kernel
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 9022597477
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03c0cf33cbccdf0c8c3e03c7c310cc7c3c00c3c3030c4ccd
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 9022629477
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x49746152e6e000e474003ae918c80000000ca04000012e281000f25d22c0003c6318c800000000603373800018001720002e90003d2318c8
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9717000a392e99c002800048e000a00272e805c80725de0000ba30e080004632382000148c64740002e9191d2e6e0000e080005232382
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73603357) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x497400e4ba46918c6311c9600240018000), (unpackWindows 4 3 5 0x1725cdc0028000), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 2) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73603357) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 9022637477
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb59800381d000a382a1540002a0c2810000000ca04000012c2810000f830a0405ac14f7c0016aa7bdf0005a80009a400000000602b338000180016a3829f0005abdef7c0
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3df0617016a01c153c0004150617000af7c2ac800000096170000a7c185c0028009ab2000b0542ac8b598000382000aa7be154002bdef855000a0001238002a9f0ab2
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 739571797) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf7c14f8415000e0f7bd4f7c14f1c1400240018000), (unpackWindows 4 3 5 0x16a5acc0028000), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 2) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 739571797) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 9022717477
noncomputable def c396tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xabeaa8a9f100000003281016a38a9f12afa8e2a7c4016aa8a9f12afa80037c4016a04a9f1005a80009a400000000602b338000180abea0002692afa812a7c4
noncomputable def c396tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb57aa2a8d57d5ea8aa354b578e2a8d57d5e38aa354002aa2a8d52d5e04aa355f57812a8d50000a8b0a04b59800389d7d66000e2740028e2a8d5
noncomputable def c396tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1229441) c396tll c396tlr
noncomputable def c396trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb57c551aaa7d5f1546aa9f578071aaa2d5e9546aa9f57a551aaa2d5e0026aa9f578009aaa7d660000e08002800048e7d5e0001238b578071aaa
noncomputable def c396trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a807154fabea01c553eafaa55153f016b15454feafac55153f0001154585eafa800953f000a9546ac8002c551ab20000002585c05aa55153f
noncomputable def c396tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671128242) c396trl c396trr
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 779939218306) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x45514aa201c55150e2a025400240018000), (unpackWindows 8 3 5 0xabea02d5f5996b37d5e5abc0028000), c396t⟩
theorem c396tll_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tll.values = true := by
  decide +kernel
theorem c396tlr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tlr.values = true := by
  decide +kernel
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1229441) c396tll c396tlr (by decide +kernel) c396tll_closed c396tlr_closed
theorem c396trl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396trl.values = true := by
  decide +kernel
theorem c396trr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396trr.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671128242) c396trl c396trr (by decide +kernel) c396trl_closed c396trr_closed
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 2) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 779939218306) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 9278565497
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33fc03033c003f3c8c3ec00f0f1fcc40f1ccc4030f0f03313cc4cf2
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 9406565497
noncomputable def c398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33c8c3ef00c33100c0c3cf0f00f1
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c398t⟩
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  decide +kernel
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 9918565497
noncomputable def c399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3ef0cc0f100c3c3c0cc4cf2
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c399t⟩
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  decide +kernel
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 9022565537
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3310ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cffe033cc3e0fc4cf23fc8cfe
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 9022637557
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3e3cf830f3cc8cf23334fcd30c8ff2
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 9022717557
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3cff23ff4cf230f833103c7cfc00c3c3cfff0cfd
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 9022565577
noncomputable def c403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3ccfe3fc8c3e3ff833103c7cfc00c3c3cfff0cf2
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c403t⟩
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  decide +kernel
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 9022573597
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1fff033103c7c3c00c00f00fc3cfc
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3ccfe33c8ff230f8ffe
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 9022589597
noncomputable def c405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf333c0f233c8c3e0cc40f100c0c3cf0f030d
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c405t⟩
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  decide +kernel
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 9022613597
noncomputable def c406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf333ccf230f8f3e0cc40f100c3c3cfcf030d
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c406t⟩
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  decide +kernel
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 9022629597
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33103c7f3cf3f3ffc33c0ff000c0c303cc3c3c
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cc3e3cf80cf0cc8cf203343cd00c8ff2
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 9022693597
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf433103c43f1fcf3cfc00c00f0f0f3ffc
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3ccfe3fc8c3e3cf8ffe
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 9022709597
noncomputable def c409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cccf30f80f233c8f3e03c7f3c0cc7c3c00c0c3c3cf033d
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c409t⟩
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  decide +kernel
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 9022733297
noncomputable def c410tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xed97d0000028129ca7000002815f4a700000281000b200009db80000000000180017b600000180017b600009a240000c00129db8
noncomputable def c410tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x17b6000185d1000000253b8b1000050013b8c9000bd00000b25000000012e281000004a52e281000000252e615000bd00129b25
noncomputable def c410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 12929) c410tll c410tlr
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x2529747000bd0000974700005001297470000000009717000b1000094ee00011001294ee2f6d400000c270000502529eba017b10000048e0000500009ebab2fa500000382000050012e975394e500000382e94e500000382000050000048e2f6cb00000ee2
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 811748833497) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 4 5 0x2529001290000900000), (unpackWindows 11 4 5 0xed97d000bd017b62f6cb5f4a729ca7b2fa5e94e5394e50000500000), c410t⟩
theorem c410tll_closed : every (GhostNGram.checkLocal c410M c410S 3) c410tll.values = true := by
  decide +kernel
theorem c410tlr_closed : every (GhostNGram.checkLocal c410M c410S 3) c410tlr.values = true := by
  decide +kernel
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 3) c410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 12929) c410tll c410tlr (by decide +kernel) c410tll_closed c410tlr_closed
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 3) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 3) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 811748833497) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 9022733497
noncomputable def c411tllll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x8eaa5c57abc0a6800752708ea97c57abc42f97c57abc54c80002e3800000000600263000006008ea800006007cc80002e38
noncomputable def c411tlllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x54c83cb6f008f403cbaee054ca2af6f007cca2af6f0000203cbaee000222afaee043422afaee08f422afaee043403cbaee0
noncomputable def c411tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4602691156668) c411tllll c411tlllr
noncomputable def c411tllrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x6ab000753480ac25c577208ea80077b2c42f80077b2c6ab25c577206ab17c577209ab17c577200ac17c577209ab25c57720
noncomputable def c411tllrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 8 0x25d722210a4c000181d00017d7222100017b8101500000030a01000038a0a0100022980a0100025b81015
noncomputable def c411tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10630044537672) c411tllrl c411tllrr
noncomputable def c411tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8574965870336) c411tlll c411tllr
noncomputable def c411tlrll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x9b1cfa49aa96b1c0039aa99b1c0039aa96b1cfa49aa99b1c000547d001439c344d00143a946696b1c000547d00162c86085
noncomputable def c411tlrlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x8ea97b79ec900162bb86c18ea80179ec942f80179ec942d62bb86b19b1eaa49aa942d43a986b18f343a986b18f362bb86b1
noncomputable def c411tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7361215634089) c411tlrll c411tlrlr
noncomputable def c411tlrrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x8eaa5c064f542f800e64f58ea97c064f542f97c064f50a865b8a0d58eaa5b79ec942fa5b79ec90a857b8a0d58ea800e64f5
noncomputable def c411tlrrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 8 0x8f343d2591d8f362c8591d42d43d2591d0a843cb7d150a84fa46af90a86aa46af90a862af7d1542d62c8591d
noncomputable def c411tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4602690823413) c411tlrrl c411tlrrr
noncomputable def c411tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4602455367369) c411tlrl c411tlrr
noncomputable def c411tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 707596069425) c411tll c411tlr
noncomputable def c411trlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x9b1e5d74f419b1d7d74f410a865d74f416b1e5d74f410a857d74f419b1d7b8a1356b1e5b8a1359b1e5b8a1356b1d7d74f41
noncomputable def c411trllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x7d3c0003e5e8f340000e0e0014007262a553c0003e5e00140000e0e9b1e2af55556b1c3cb55559b1c3cb555526540000e0e
noncomputable def c411trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7361082119509) c411trlll c411trllr
noncomputable def c411trlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x6b0c00796a642d65d58e928f365d58e920a8c00796a642d57d58e9200165c5426242d401f8e928f3401f8e928f357d58e92
noncomputable def c411trlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 8 0xb0e5c55eee6b0d7c55eee9b0d7c55eee7d3c3cbaade553e2afaade7d3e2afaade553c3cbaade0b0d7c55eee
noncomputable def c411trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10654740616870) c411trlrl c411trlrr
noncomputable def c411trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5767512674) c411trll c411trlr
noncomputable def c411trrll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x54f40001c1f429c3cb8b5e8e9c3cb8b5e000000714178e9e2af8b5e9b0e5c55eee00462af8b5e429e2af8b5e00443cb8b5e
noncomputable def c411trrlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 8 0xa865c5909f6b1d7c5909f9b1d7c5909f00143cb708f00017c5304700025c530470a4c00738570a857c5909f
noncomputable def c411trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8586713373727) c411trrll c411trrlr
noncomputable def c411trrrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x54f43cb81178f343cb710f54f62af81177cf62af81178f362af710f9b1e5c5909f00162af710f42d62af710f42d43cb710f
noncomputable def c411trrrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 8 0x42fa5d5493f42f97d5493f8eaa5d5493f42f801f493f6b1c007a5379b1c007a5378ea801f493f8ea97d5493f
noncomputable def c411trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8586777035031) c411trrrl c411trrrr
noncomputable def c411trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7361133908127) c411trrl c411trrr
noncomputable def c411tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7356838928110) c411trl c411trr
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7360898179381) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 2 7 0x25d55f543cb97157c58abc01f001c000), (unpackWindows 10 2 7 0x8f366c76b1d0be42d63aa0a842930014000), c411t⟩
theorem c411tllll_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tllll.values = true := by
  decide +kernel
theorem c411tlllr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tlllr.values = true := by
  decide +kernel
theorem c411tlll_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4602691156668) c411tllll c411tlllr (by decide +kernel) c411tllll_closed c411tlllr_closed
theorem c411tllrl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tllrl.values = true := by
  decide +kernel
theorem c411tllrr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tllrr.values = true := by
  decide +kernel
theorem c411tllr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10630044537672) c411tllrl c411tllrr (by decide +kernel) c411tllrl_closed c411tllrr_closed
theorem c411tll_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8574965870336) c411tlll c411tllr (by decide +kernel) c411tlll_closed c411tllr_closed
theorem c411tlrll_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tlrll.values = true := by
  decide +kernel
theorem c411tlrlr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tlrlr.values = true := by
  decide +kernel
theorem c411tlrl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7361215634089) c411tlrll c411tlrlr (by decide +kernel) c411tlrll_closed c411tlrlr_closed
theorem c411tlrrl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tlrrl.values = true := by
  decide +kernel
theorem c411tlrrr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tlrrr.values = true := by
  decide +kernel
theorem c411tlrr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4602690823413) c411tlrrl c411tlrrr (by decide +kernel) c411tlrrl_closed c411tlrrr_closed
theorem c411tlr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4602455367369) c411tlrl c411tlrr (by decide +kernel) c411tlrl_closed c411tlrr_closed
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 707596069425) c411tll c411tlr (by decide +kernel) c411tll_closed c411tlr_closed
theorem c411trlll_closed : every (GhostNGram.checkLocal c411M c411S 1) c411trlll.values = true := by
  decide +kernel
theorem c411trllr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411trllr.values = true := by
  decide +kernel
theorem c411trll_closed : every (GhostNGram.checkLocal c411M c411S 1) c411trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7361082119509) c411trlll c411trllr (by decide +kernel) c411trlll_closed c411trllr_closed
theorem c411trlrl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411trlrl.values = true := by
  decide +kernel
theorem c411trlrr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411trlrr.values = true := by
  decide +kernel
theorem c411trlr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10654740616870) c411trlrl c411trlrr (by decide +kernel) c411trlrl_closed c411trlrr_closed
theorem c411trl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5767512674) c411trll c411trlr (by decide +kernel) c411trll_closed c411trlr_closed
theorem c411trrll_closed : every (GhostNGram.checkLocal c411M c411S 1) c411trrll.values = true := by
  decide +kernel
theorem c411trrlr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411trrlr.values = true := by
  decide +kernel
theorem c411trrl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8586713373727) c411trrll c411trrlr (by decide +kernel) c411trrll_closed c411trrlr_closed
theorem c411trrrl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411trrrl.values = true := by
  decide +kernel
theorem c411trrrr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411trrrr.values = true := by
  decide +kernel
theorem c411trrr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8586777035031) c411trrrl c411trrrr (by decide +kernel) c411trrrl_closed c411trrrr_closed
theorem c411trr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7361133908127) c411trrl c411trrr (by decide +kernel) c411trrl_closed c411trrr_closed
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7356838928110) c411trl c411trr (by decide +kernel) c411trl_closed c411trr_closed
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7360898179381) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 9022749217
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c31f0c7331
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc3e033ccf2f037032f0cbcf2
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 9086757217
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf30f8cf2f3cb003c3c7f3103c733100c03313cc7c0d
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 9726757217
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c73313cc7f31c0c7c3100c0c3000c4331
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33cc3ec0cc00ff0c8cf203370cd30cbcf2
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 9022773397
noncomputable def c415t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c00cf0c3c83032fc0c8303e003c7f03100cc40031000c0300c3c0c4f00d
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c415t⟩
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 2) c415t.values = true := by
  decide +kernel
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 9022773597
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccf230f80f100c0c3c0cc7c0d
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 9022789217
noncomputable def c417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf33c8c3e03c40300cc7c0d
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c417t⟩
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  decide +kernel
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 9406797217
noncomputable def c418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3e000cc0f0037c0d00c033103c4cf2
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c418t⟩
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  decide +kernel
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 10046797217
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff37c0dfc37ccd03c43f100c00f00cc400d
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3c0cf33f8ffe3fc8c3e3cf8033
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 9022813277
noncomputable def c420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c73313cc7f3130c7c3100c3c30f030331
noncomputable def c420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33fcf230f80cfc0cbc32f0f4cfdf3f4cf2
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c420t⟩
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tl.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tr.values = true := by
  decide +kernel
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 9726837217
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0f033cc3ef3f4cf2f0ccc3df0f433100c3c3003c4cfd
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 9022853597
noncomputable def c422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3cff2fff4cf230f80f1f0f4ffc00c0cfc0cc7cfd
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c422t⟩
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  decide +kernel
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 9022869217
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3ccfe3fc8c3e3ffbcfdfff40f100c0331f0f4cf2
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 9406877217
noncomputable def c424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf333cf3e33c8c3e030fc3d0cf433100c033003c7f3d
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c424t⟩
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  decide +kernel
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 10046877217
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff433dfcf7cfd03c43f100c03f00cc7c3d
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cf33f8ffe3fc8c3e3cf80f3
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 9022933217
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf333fc3e3cfbf3e0c34cf200c033103c4c3e
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 9406949217
noncomputable def c427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c323ccbf0d00c8c3203c430d00c03300cc4f0d
noncomputable def c427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ff3e030c0cf30fbc3e33cbcf200f8f3e
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c427t⟩
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tl.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tr.values = true := by
  decide +kernel
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 10046949217
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc8cf2f3c8f3230cbc32fccbf0d0c34f0d03c40300fc03310fc4032
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccf03cc0cff33cffe33fbcfe3cf803e30fbc3efcfbffe
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 9406957217
noncomputable def c429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cccf3cfbf3e000ccf230f80f100c03310c37c3e
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c429t⟩
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  decide +kernel
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 10046957217
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8cf23fc8c3e03c43f100c00f00cc430d
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cf3ffbffefcf8cfef3f8033
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 9022973297
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d3cf7c310cc40f13333ccc00c0cf0f3c0c31
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fc3ec03c0cff0c8cf20ff4ffdfff4c3e
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 9023013217
noncomputable def c432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8cf23fc8c3e03c43f100c00f00cc433d
noncomputable def c432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3cffefcf8cfef3fbffe
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c432t⟩
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tl.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tr.values = true := by
  decide +kernel
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 9023029217
noncomputable def c433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cccff0f8f3efcf80f233c80f100c03310cf4c3e
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c433t⟩
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  decide +kernel
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 9407037217
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf333ff3ef0f8f3e030c33d33c833100c033003c4c3e
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 10047037217
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8cf23fc8c3e03c43f100c03f00cc433d
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cf3ffbffefcf8cfef3f80f3
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 9023053217
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc34f0d3fc4cf10fc4c0d0cc43f0cfc00f000c3030c3c00f1
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33c0cf333c3cffffbcfe3ffbc3e3fc8c3e33fbc0f
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 9087061217
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03430df3c70f133c4c0dfcc73313cc703100c30300cc40f1
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0cff00fc0fc33fcf230f8c323c37f0d33cbc3e
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 9727061217
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f1c034f31fcc40f1c0c433100c3c3000c7331
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33cc3ef0cfc0f30c8cf2f034ccdf337cf2
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 9087069217
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc37c0d0c3700df3c400d30370f1fcc40f1ccc4030c0c03313cc4cf1
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f0cf333fc0f300cc0f033cc3e33cbcf203cbf0d00cb032c3cbc3e
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 9087077217
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33fc0f033cc3e33cbcf2c00cc0d03c70f13cc40300cc7331fcc7c0d
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 9727077217
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0dc3c4c0dfcc73313cc40f1f0c703130c7c3000c0c3000c4331
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cff03c0cf003f033f0cf00ff3cbc3233cbccdc334ccd30c8c3e
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 10047077217
noncomputable def c442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0f033ccf230fb03303c4c0d00c0cf00cc43cd
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c442t⟩
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  decide +kernel
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 9023093237
noncomputable def c443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33c8c3ef03c0f100c000c0cc4c0d
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c443t⟩
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  decide +kernel
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part182
