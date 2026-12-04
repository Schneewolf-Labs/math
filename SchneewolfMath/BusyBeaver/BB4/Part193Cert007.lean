import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c654M : Machine 4 := unpackMachine4 1112319277
noncomputable def c654tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3303f0ccfc30330ccc0333c0cccc3333f0cc3c33cf0cccc00030cc0c33c30cfcc33ff0
noncomputable def c654tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f31cccc43f3100cc43c31cf0c433310c0c43fcccff3033cc0f3333cccccf333031
noncomputable def c654tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c654tll c654tlr
noncomputable def c654trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc803f230fc80cf233cc8c0f2333c8cc3233ff4c03230ff40ff1303f4ccfd03ff4c332
noncomputable def c654trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff303fcc3ff30cfccc3ce33f3b33f30333800ce30338c30e30038cc0e33c38ccce
noncomputable def c654tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c654trl c654trr
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c654t⟩
theorem c654tll_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tll.values = true := by
  decide +kernel
theorem c654tlr_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tlr.values = true := by
  decide +kernel
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c654tll c654tlr (by decide +kernel) c654tll_closed c654tlr_closed
theorem c654trl_closed : every (GhostNGram.checkLocal c654M c654S 2) c654trl.values = true := by
  decide +kernel
theorem c654trr_closed : every (GhostNGram.checkLocal c654M c654S 2) c654trr.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c654trl c654trr (by decide +kernel) c654trl_closed c654trr_closed
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 2) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 1176319277
noncomputable def c655tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0cccc303f0ccf0333ff0cc030330ccf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c655tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc43f310ccc73c3100cc73331cc0c73fcc0c0c73ccccc3303cccccf303c31
noncomputable def c655tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c655tll c655tlr
noncomputable def c655trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff200fc8c3f2033c8cf32303c8ccf2330c8cffd300c8ccfd003c4c0fd30ff4c332
noncomputable def c655trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcf3ff30cfcc0fce33f3b33f333338c0ce03338cf0e33038c30e00338c3ce
noncomputable def c655tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c655trl c655trr
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c655t⟩
theorem c655tll_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tll.values = true := by
  decide +kernel
theorem c655tlr_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tlr.values = true := by
  decide +kernel
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c655tll c655tlr (by decide +kernel) c655tll_closed c655tlr_closed
theorem c655trl_closed : every (GhostNGram.checkLocal c655M c655S 2) c655trl.values = true := by
  decide +kernel
theorem c655trr_closed : every (GhostNGram.checkLocal c655M c655S 2) c655trr.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c655trl c655trr (by decide +kernel) c655trl_closed c655trr_closed
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 2) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 2587399277
noncomputable def c656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccd03c70f10334cccf333c3000c0c303030031
noncomputable def c656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f3fcbff2c03b0f20fcbc32c0c8c3203cb3f2
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c656t⟩
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tl.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tr.values = true := by
  decide +kernel
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 1307439277
noncomputable def c657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ffc0ccc3f33cf000c3c3003c03f0
noncomputable def c657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fc03b0cecf38f323334fcd30c83f2
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c657t⟩
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tl.values = true := by
  decide +kernel
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tr.values = true := by
  decide +kernel
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 2587439277
noncomputable def c658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30c83f2c0380f100c3c303330ccd
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c658t⟩
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  decide +kernel
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 7707439277
noncomputable def c659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330e0c3cc320fcb00e33300f100c3c30fcc0ccd
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c659t⟩
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  decide +kernel
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 20507439277
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ccc3f300f103c3cf000c3c30fcc3ff0
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcc3b0cecf383f23f34c323ccb00e
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 21787439277
noncomputable def c661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330e0cfcc320fcb00e33300f100c3c30fcc0ccd
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c661t⟩
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  decide +kernel
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 2587479277
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd03c70f103f4cccf333c3000c0c30f033031
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f3fcbff2c03bcf20fcbc32c0c8c3233cb3f2
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 15387479277
noncomputable def c663tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fc31fc0c4fc310f330ff300c330f0313ccc0fc300ccc0f030000c030300f0c03f30
noncomputable def c663tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfd003f430fd3ffc4f3f1fcfc7fff13f3c4f0f1fc3c7ff31fccc4ff31003c7fcf1
noncomputable def c663tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c663tll c663tlr
noncomputable def c663trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ce33c383f0e0cc38030e30c380f0e0303803f2300380c32000c830320f0c8cc0e
noncomputable def c663trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfcff3f0ccfc3c3f3f0fcf33f0c0fc3fce3ff3833ce0f338fcce3cf38f03f
noncomputable def c663tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c663trl c663trr
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c663t⟩
theorem c663tll_closed : every (GhostNGram.checkLocal c663M c663S 2) c663tll.values = true := by
  decide +kernel
theorem c663tlr_closed : every (GhostNGram.checkLocal c663M c663S 2) c663tlr.values = true := by
  decide +kernel
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 2) c663tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c663tll c663tlr (by decide +kernel) c663tll_closed c663tlr_closed
theorem c663trl_closed : every (GhostNGram.checkLocal c663M c663S 2) c663trl.values = true := by
  decide +kernel
theorem c663trr_closed : every (GhostNGram.checkLocal c663M c663S 2) c663trr.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 2) c663tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c663trl c663trr (by decide +kernel) c663trl_closed c663trr_closed
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 2) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 7707519277
noncomputable def c664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ffc0ccc3f33f3000c3c300cc3cf0
noncomputable def c664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcc3b0cecf383f23ff4c323ccb00e
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c664t⟩
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tl.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tr.values = true := by
  decide +kernel
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 14107519277
noncomputable def c665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30c83f2c0380f100c3c303330cfd
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c665t⟩
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  decide +kernel
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 15387519277
noncomputable def c666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30c83f2c0380f100c3c303330cfd
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c666t⟩
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  decide +kernel
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 20507519277
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13330fcc03c43f000c3c30f3c3ff0
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff0cecf383f23ff4c323ccb00e
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 21787519277
noncomputable def c668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4fcc03c7ff000c3c30f3c0ccc
noncomputable def c668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff0cecf383f23ff4c323ccb00e
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c668t⟩
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tl.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tr.values = true := by
  decide +kernel
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 23067519277
noncomputable def c669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff0cecf383f230c8f32c038cfd3f300f1ffc0030f0c3cf03330ffd
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c669t⟩
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  decide +kernel
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 94567277
noncomputable def c670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4ccc3f300f1c3c03f000c303003c33f0
noncomputable def c670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03cf38c030c0f0ce3fc43f2c0383ce
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c670t⟩
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tl.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tr.values = true := by
  decide +kernel
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 158615277
noncomputable def c671tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x59b6a1c000e000e0500038ecd814000edb36052689800040c000000006026838000180dc0e0000603709800040c
noncomputable def c671tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2689d9b64349a2601d90d37098076434052601d90d3709d9b66a0dc2601d9a8014980766a09a2766d9a80149d9b66a0
noncomputable def c671tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2648250476192) c671tlll c671tllr
noncomputable def c671tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36cd28101f601da19007dd9b68640000000ca0400059b66d0052766d90d007d80766c001f766d9b0007d8000864
noncomputable def c671tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x84d03b36d3407759b6ca944d03b36d340770000ca984d0000ec769340003b1d3ee0000ec740770076ca9
noncomputable def c671tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1182189763357) c671tlrl c671tlrr
noncomputable def c671tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3782215427124) c671tll c671tlr
noncomputable def c671trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b6cdb6d3ee0db36d3400a36cdb4d000e3b36db613436cdb4d3ee03b36d3400a0ecdb4d44d0db36d3693436cdb4d
noncomputable def c671trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe00676e8078007653601e166d94d800059a538284d00000e08fb8000038200000194e08078000050e
noncomputable def c671trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1182189749122) c671trll c671trlr
noncomputable def c671trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xfb80ecd9da44d03b3676a1340ecd9daa4d03b3676a93400039da000edb676e913400039da84d0000e768fb800039da
noncomputable def c671trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xedb29d0c003800a743000e3b29d0cfb836cd9da44d0db3676a13436cd9daa4d0db3676800a36cd9da
noncomputable def c671trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2699876826) c671trrl c671trrr
noncomputable def c671tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 955096506) c671trl c671trr
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2831472712525) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2cdb00766d9a3b340018000), (unpackWindows 11 3 5 0x3ec00a0293dc27344cfb8526884d089a00038000), c671t⟩
theorem c671tlll_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tlll.values = true := by
  decide +kernel
theorem c671tllr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tllr.values = true := by
  decide +kernel
theorem c671tll_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2648250476192) c671tlll c671tllr (by decide +kernel) c671tlll_closed c671tllr_closed
theorem c671tlrl_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tlrl.values = true := by
  decide +kernel
theorem c671tlrr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tlrr.values = true := by
  decide +kernel
theorem c671tlr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1182189763357) c671tlrl c671tlrr (by decide +kernel) c671tlrl_closed c671tlrr_closed
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3782215427124) c671tll c671tlr (by decide +kernel) c671tll_closed c671tlr_closed
theorem c671trll_closed : every (GhostNGram.checkLocal c671M c671S 2) c671trll.values = true := by
  decide +kernel
theorem c671trlr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671trlr.values = true := by
  decide +kernel
theorem c671trl_closed : every (GhostNGram.checkLocal c671M c671S 2) c671trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1182189749122) c671trll c671trlr (by decide +kernel) c671trll_closed c671trlr_closed
theorem c671trrl_closed : every (GhostNGram.checkLocal c671M c671S 2) c671trrl.values = true := by
  decide +kernel
theorem c671trrr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671trrr.values = true := by
  decide +kernel
theorem c671trr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2699876826) c671trrl c671trrr (by decide +kernel) c671trrl_closed c671trrr_closed
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 955096506) c671trl c671trr (by decide +kernel) c671trl_closed c671trr_closed
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 2) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2831472712525) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 158639277
noncomputable def c672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8cf2c3c40cdc337cccc0c7c0c00c0c3033300f1
noncomputable def c672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0fc030c0f303ffcb00e0fcb3f23fc8c03
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c672t⟩
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tl.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tr.values = true := by
  decide +kernel
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 158695277
noncomputable def c673tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcc03f303fcc3cf33f0cc0cf33f3cc0c330f00cfc030f3f0000c33030fcfc0f0cc
noncomputable def c673tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fffd0fff4fffdf3fc40ff133fc7c0fd30fc7c0f100fc400f1300c7c031303c7c3f1
noncomputable def c673tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262092) c673tll c673tlr
noncomputable def c673trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0cef0038c0cefffc83ff23ffc8c00efcfc833f23cfcbf0f20c3c8f0f200fc80ff2
noncomputable def c673trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff030fc0cff03fcc0c33033cc0c0f033c00fcfce0c00c0fce30f3bc3ce33f3bf003
noncomputable def c673tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c673trl c673trr
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c673t⟩
theorem c673tll_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tll.values = true := by
  decide +kernel
theorem c673tlr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tlr.values = true := by
  decide +kernel
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262092) c673tll c673tlr (by decide +kernel) c673tll_closed c673tlr_closed
theorem c673trl_closed : every (GhostNGram.checkLocal c673M c673S 2) c673trl.values = true := by
  decide +kernel
theorem c673trr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673trr.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c673trl c673trr (by decide +kernel) c673trl_closed c673trr_closed
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 2) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 158711277
noncomputable def c674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40f1c3c40fd3333ccc00c0c30f033031
noncomputable def c674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03ffcb00e300f3f233cbcf20fc8ff2
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c674t⟩
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tl.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tr.values = true := by
  decide +kernel
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 158719277
noncomputable def c675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8cf2c3c40fdc3f7cccc0c7c0c00c0c3033300f1
noncomputable def c675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0fc030f0f3c3ffcb00e0fcb3f23fc8c03
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c675t⟩
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tl.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tr.values = true := by
  decide +kernel
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 222615277
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1033c430ccccfc33ff00f3303f30cc3c00330000c330300ccc33cf0
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c3c0330038c30e33c38c33233cc8cfcd03334c3cd300c803f2
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 2) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 222623277
noncomputable def c677tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f0c0c333330ccc030330c0fc3333f0cffc330f0000c33030cf3c0300c
noncomputable def c677tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f34cfcdcfcc400f1303343331cccc733cc0f3333ccccff303f31
noncomputable def c677tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c677tll c677tlr
noncomputable def c677trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf0e30338c00e30fc8cff230c380cf2333c800f230cc8cf32303c803f2
noncomputable def c677trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0f3f0300c0c3303ccc0f30030f00ccfce33338c3ce0c00f3c03
noncomputable def c677tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c677trl c677trr
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c677t⟩
theorem c677tll_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tll.values = true := by
  decide +kernel
theorem c677tlr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tlr.values = true := by
  decide +kernel
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c677tll c677tlr (by decide +kernel) c677tll_closed c677tlr_closed
theorem c677trl_closed : every (GhostNGram.checkLocal c677M c677S 2) c677trl.values = true := by
  decide +kernel
theorem c677trr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677trr.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c677trl c677trr (by decide +kernel) c677trl_closed c677trr_closed
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 2) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 222631277
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cd0c33000f13033433f0000c330303c3c03ff0
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c0f0e0c00c03f2300c8333203cc8c00e
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 2) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 222639277
noncomputable def c679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303203cb0f103370cd3333ccc00c0c3030300f1
noncomputable def c679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0fc030c0f303ffcb00e0fcb3f23fc8c03
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c679t⟩
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tl.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tr.values = true := by
  decide +kernel
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 222695277
noncomputable def c680tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0303ff0cffc333f0000c330300cfc00ff0
noncomputable def c680tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f400f103fc43fcccc33033ccccf333fcc
noncomputable def c680tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c680tll c680tlr
noncomputable def c680trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300380ff233fc803f233ff4c032303c8c3f2
noncomputable def c680trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc0f33030fc0f300330f38cfce0c00c3303
noncomputable def c680tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c680trl c680trr
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c680t⟩
theorem c680tll_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tll.values = true := by
  decide +kernel
theorem c680tlr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tlr.values = true := by
  decide +kernel
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c680tll c680tlr (by decide +kernel) c680tll_closed c680tlr_closed
theorem c680trl_closed : every (GhostNGram.checkLocal c680M c680S 2) c680trl.values = true := by
  decide +kernel
theorem c680trr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680trr.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c680trl c680trr (by decide +kernel) c680trl_closed c680trr_closed
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 2) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 222703277
noncomputable def c681tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f2303f4c0320cfc73fcc003c733f1ccf3330cc0cf33300c000c330300c3303fcc
noncomputable def c681tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0303c0c3f030cc0c3003cc00f330303f38c0ce30f38cff230fc80ff230038cfce
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c681t⟩
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tl.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tr.values = true := by
  decide +kernel
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 2) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 222711277
noncomputable def c682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00f00e300cff20fcb3f2ffcb0fdc3c40fdf33003030c0ccc03c7032
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c682t⟩
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  decide +kernel
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 222719277
noncomputable def c683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f203cb0fdc0cb0f2c3c7ccc03c4c0c00c0c3033300fd
noncomputable def c683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0ffc30f0cf03fc0f3c30c0cc03f00c0ceffcb00ec33b303
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c683t⟩
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tl.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tr.values = true := by
  decide +kernel
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 286567277
noncomputable def c684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300fc03000fff2c03b003cfcb0f10fcbccc00c0ccc03c4ff2
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c684t⟩
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  decide +kernel
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 414575277
noncomputable def c685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c0320fcb00e33300f100c0c3000300cd
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c685t⟩
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  decide +kernel
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 414583277
noncomputable def c686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c400df33003103c4c0cf03000c00c0c30c030ccc
noncomputable def c686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc033fcbff2c03b0f20fcb032c33403203cb3f2
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c686t⟩
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tl.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tr.values = true := by
  decide +kernel
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 414591277
noncomputable def c687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc030fc800ec0380f1033400c00c0c303330032
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c687t⟩
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  decide +kernel
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 414615277
noncomputable def c688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c400c3330fcc3cc0cf000c0c300cc0ff0
noncomputable def c688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f0cecf38c030fcb00e0f340320ccb30e
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c688t⟩
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tl.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tr.values = true := by
  decide +kernel
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 414623277
noncomputable def c689tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x1caaa4464001ebb844640001f2e1c1c1c840002a2845040003c54646c000100c001c003181400000000600101c00006003c1c000060000005161c1c
noncomputable def c689tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0xe89b4679048b28e4678d4793c190a2d81d24829aef85b2923a78d48b2923a78d4790c813629094d4190649c94d481398c45b28e4678d4
noncomputable def c689tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8331189046896) c689tlll c689tllr
noncomputable def c689tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x4504829995c00000030a010eb68d295545b168d295548b168d295540eb58d295545b158d295540eb53d295545b153d295548b153d295548b158d29554
noncomputable def c689tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0xe898d2aaf10e893d2aaf15b293d2aaf18b293d2aaf10002bb83239450419052798278003201d646c19026210000aaa323900380155485
noncomputable def c689tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 3719441883165) c689tlrl c689tlrr
noncomputable def c689tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10227417113924) c689tll c689tlr
noncomputable def c689trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x44f0851a53d94f0851a53d00394d7712544f0827a53d94f0827a53d8b2a8d2aaf144f09b1a50d8b298d2aaf10e8a8d2aaf15b2a8d2aaf194f09b1a50d
noncomputable def c689trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x1e9555a8a6b30190384e003800a425a6ac8813486e0001c190e020e30000140e82780000e0200001850e0200015190e026ac80033642
noncomputable def c689trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 3719441681922) c689trll c689trlr
noncomputable def c689trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x8b169558b2a44f08369f1a0eb69558b2a5b169558b2a94f09a486ea0e888297d060e8801582aa00394be92ba0e894d782e294f081c9f1a
noncomputable def c689trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x45048368d33001d4be5c8b94d49a474cb94d481c8d335b288516b4a8b288516b4a8b288276b4a5b289b16b4a8b289b16b4a001c00a2c33
noncomputable def c689trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 6264346602314) c689trrl c689trrr
noncomputable def c689tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9015162596518) c689trl c689trr
noncomputable def c689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 6264626260721) c689tl c689tr
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 2 7 0x535e8d263493d221454beaee083626c4aaa20a4827269081c0054813064000a000c000), (unpackWindows 17 2 7 0x22ca5b2a2c55b1514194f113c94d5ab20eb43a2827991b0038d88001c000), c689t⟩
theorem c689tlll_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tlll.values = true := by
  decide +kernel
theorem c689tllr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tllr.values = true := by
  decide +kernel
theorem c689tll_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8331189046896) c689tlll c689tllr (by decide +kernel) c689tlll_closed c689tllr_closed
theorem c689tlrl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tlrl.values = true := by
  decide +kernel
theorem c689tlrr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tlrr.values = true := by
  decide +kernel
theorem c689tlr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 3719441883165) c689tlrl c689tlrr (by decide +kernel) c689tlrl_closed c689tlrr_closed
theorem c689tl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10227417113924) c689tll c689tlr (by decide +kernel) c689tll_closed c689tlr_closed
theorem c689trll_closed : every (GhostNGram.checkLocal c689M c689S 1) c689trll.values = true := by
  decide +kernel
theorem c689trlr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689trlr.values = true := by
  decide +kernel
theorem c689trl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 3719441681922) c689trll c689trlr (by decide +kernel) c689trll_closed c689trlr_closed
theorem c689trrl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689trrl.values = true := by
  decide +kernel
theorem c689trrr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689trrr.values = true := by
  decide +kernel
theorem c689trr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 6264346602314) c689trrl c689trrr (by decide +kernel) c689trrl_closed c689trrr_closed
theorem c689tr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9015162596518) c689trl c689trr (by decide +kernel) c689trl_closed c689trr_closed
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 6264626260721) c689tl c689tr (by decide +kernel) c689tl_closed c689tr_closed
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 414631277
noncomputable def c690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334ccc3f300f133c0ff000c0c303cc000c
noncomputable def c690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c33b3ce300f00e00c83320fcb30e
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c690t⟩
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  decide +kernel
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 414639277
noncomputable def c691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334ccc3f300f133c0ff000c0c303cc000c
noncomputable def c691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f3ce300c303c03b30e00c83320fcb0ce
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c691t⟩
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tl.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tr.values = true := by
  decide +kernel
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 414655277
noncomputable def c692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4cccf3300f1c030c0c00c0c300033c0c
noncomputable def c692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fff2c038c030fcb3f2c3f4032c0c8ff2
noncomputable def c692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c692tl c692tr
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c692t⟩
theorem c692tl_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tl.values = true := by
  decide +kernel
theorem c692tr_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tr.values = true := by
  decide +kernel
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c692tl c692tr (by decide +kernel) c692tl_closed c692tr_closed
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 414695277
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc400c3330fcc33c03f000c0c303cc0ff0
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f0cecf38c030fcb00e0ff40320ccb30e
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 414703277
noncomputable def c694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ccc3f300f133c0ff000c0c303cc000c
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f0cecf38c030fcb00e0ff40320ccb30e
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c694t⟩
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tl.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 414711277
noncomputable def c695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c0320fcb00e33300f100c0c3000300fd
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c695t⟩
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  decide +kernel
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 414719277
noncomputable def c696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf103f400c3330fcc3cc0cf000c0c300cc0ff0
noncomputable def c696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f3ce300cf03c03b30e00c83320fcb0ce
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c696t⟩
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tl.values = true := by
  decide +kernel
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tr.values = true := by
  decide +kernel
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 478575277
noncomputable def c697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc030fcb00e03c4030333000d
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c697t⟩
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  decide +kernel
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 478583277
noncomputable def c698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0d00340f1c3c700d00c4cccf330c0c00c0c30f033031
noncomputable def c698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03f00fff2cfc8ff2c038cf2f3c80f2c337032c3c83f2
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c698t⟩
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tl.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tr.values = true := by
  decide +kernel
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 478591277
noncomputable def c699tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0c0c3333330cc3c0300c0f0c33c30000c03030cc0c03330
noncomputable def c699tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cd000c8c0cd03334cccd003c4000d0c0c40c310f0c400cd
noncomputable def c699tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c699tll c699tlr
noncomputable def c699trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c0e3303b000e300380c0e003c803f2030c8cc3230cc8000e
noncomputable def c699trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c0c0c033300c03030000cc003c0c3800cec03383003
noncomputable def c699tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c699trl c699trr
noncomputable def c699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c699tl c699tr
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c699t⟩
theorem c699tll_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tll.values = true := by
  decide +kernel
theorem c699tlr_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tlr.values = true := by
  decide +kernel
theorem c699tl_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c699tll c699tlr (by decide +kernel) c699tll_closed c699tlr_closed
theorem c699trl_closed : every (GhostNGram.checkLocal c699M c699S 2) c699trl.values = true := by
  decide +kernel
theorem c699trr_closed : every (GhostNGram.checkLocal c699M c699S 2) c699trr.values = true := by
  decide +kernel
theorem c699tr_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c699trl c699trr (by decide +kernel) c699trl_closed c699trr_closed
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 2) c699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c699tl c699tr (by decide +kernel) c699tl_closed c699tr_closed
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 478615277
noncomputable def c700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc030fcb00e03c4030333000d
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c700t⟩
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  decide +kernel
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 478623277
noncomputable def c701tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0cc3c33cf0ccfc33330000c33030cf0c33f30
noncomputable def c701tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c433310fcc400310f03030cc0f3300c31
noncomputable def c701tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c701tll c701tlr
noncomputable def c701trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2330c8c33233cc8cfcd30334cccd30f34c032
noncomputable def c701trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c30030f00ccf0e30038cc0e30c380cce
noncomputable def c701tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c701trl c701trr
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c701t⟩
theorem c701tll_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tll.values = true := by
  decide +kernel
theorem c701tlr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tlr.values = true := by
  decide +kernel
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c701tll c701tlr (by decide +kernel) c701tll_closed c701tlr_closed
theorem c701trl_closed : every (GhostNGram.checkLocal c701M c701S 2) c701trl.values = true := by
  decide +kernel
theorem c701trr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701trr.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c701trl c701trr (by decide +kernel) c701trl_closed c701trr_closed
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 2) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 478631277
noncomputable def c702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334fcc03c400d33c0ff000c0c303cc0ccc
noncomputable def c702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c33b3ce300f00e00c83320fcb30e
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c702t⟩
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tl.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tr.values = true := by
  decide +kernel
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 478639277
noncomputable def c703tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0cc3c33cf0ccfc33330000c33030cf0c33f30
noncomputable def c703tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30334000d0303400310f03030cc0f33000f1
noncomputable def c703tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c703tll c703tlr
noncomputable def c703trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc8cf32003c8cc3230f34cfcd300c8c332
noncomputable def c703trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c3c030cc0c000333038c30e33c383003
noncomputable def c703tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c703trl c703trr
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c703t⟩
theorem c703tll_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tll.values = true := by
  decide +kernel
theorem c703tlr_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tlr.values = true := by
  decide +kernel
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c703tll c703tlr (by decide +kernel) c703tll_closed c703tlr_closed
theorem c703trl_closed : every (GhostNGram.checkLocal c703M c703S 2) c703trl.values = true := by
  decide +kernel
theorem c703trr_closed : every (GhostNGram.checkLocal c703M c703S 2) c703trr.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c703trl c703trr (by decide +kernel) c703trl_closed c703trr_closed
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 2) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 478655277
noncomputable def c704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4c3d03c70f100f7c0c3333c3000c0c303033ccc
noncomputable def c704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc033fcbff2c03b0320fc8cfd03f70fdf3f73f2
noncomputable def c704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c704tl c704tr
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c704t⟩
theorem c704tl_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tl.values = true := by
  decide +kernel
theorem c704tr_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tr.values = true := by
  decide +kernel
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c704tl c704tr (by decide +kernel) c704tl_closed c704tr_closed
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 478679277
noncomputable def c705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc030fcb00e03c4030333003d
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c705t⟩
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  decide +kernel
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 478695277
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cf03c33b00ecc3b3ce00f40f10fc4ccc00c00f03f303f2
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 478703277
noncomputable def c707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc030fcb00e03c4030333003d
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c707t⟩
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  decide +kernel
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 478711277
noncomputable def c708tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c330300c0f03030cccccc330f0000c33030cf0c33cf0
noncomputable def c708tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff43c3d303f4ccfd003c4003d3f330f3cc030c4303d
noncomputable def c708tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c708tll c708tlr
noncomputable def c708trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3038c00ef0038cc0e00fc833f2330c8c332003c83ff2
noncomputable def c708trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc0c3c033f00c0303f33383003f0c3800cef0338f003
noncomputable def c708tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c708trl c708trr
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c708t⟩
theorem c708tll_closed : every (GhostNGram.checkLocal c708M c708S 2) c708tll.values = true := by
  decide +kernel
theorem c708tlr_closed : every (GhostNGram.checkLocal c708M c708S 2) c708tlr.values = true := by
  decide +kernel
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 2) c708tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c708tll c708tlr (by decide +kernel) c708tll_closed c708tlr_closed
theorem c708trl_closed : every (GhostNGram.checkLocal c708M c708S 2) c708trl.values = true := by
  decide +kernel
theorem c708trr_closed : every (GhostNGram.checkLocal c708M c708S 2) c708trr.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 2) c708tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c708trl c708trr (by decide +kernel) c708trl_closed c708trr_closed
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 2) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 478719277
noncomputable def c709tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc330f0cf3c33330000c33030cf0c33f30
noncomputable def c709tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3333f0c0c333330ccc0333c0c0cc303f0c
noncomputable def c709tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c709tlll c709tllr
noncomputable def c709tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f4003d300f40331cf33333cccff3000f1
noncomputable def c709tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ff4ccfd30ff4cf3d00cf4c33d03cf4c0fd
noncomputable def c709tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52285) c709tlrl c709tlrr
noncomputable def c709tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c709tll c709tlr
noncomputable def c709trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc8ccf200fc8c0f2330c8c33233cc80cf2
noncomputable def c709trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f38ccce30f38cf0e30038cc0e30c38c0ce
noncomputable def c709trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c709trll c709trlr
noncomputable def c709trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c3f03cfc0c3303cc00c3c03cf00f3303
noncomputable def c709trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff0f33c30ff0f3cc3cc30c0cc30f30c33c3
noncomputable def c709trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12483) c709trrl c709trrr
noncomputable def c709tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12291) c709trl c709trr
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c709t⟩
theorem c709tlll_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tlll.values = true := by
  decide +kernel
theorem c709tllr_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tllr.values = true := by
  decide +kernel
theorem c709tll_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c709tlll c709tllr (by decide +kernel) c709tlll_closed c709tllr_closed
theorem c709tlrl_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tlrl.values = true := by
  decide +kernel
theorem c709tlrr_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tlrr.values = true := by
  decide +kernel
theorem c709tlr_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52285) c709tlrl c709tlrr (by decide +kernel) c709tlrl_closed c709tlrr_closed
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c709tll c709tlr (by decide +kernel) c709tll_closed c709tlr_closed
theorem c709trll_closed : every (GhostNGram.checkLocal c709M c709S 2) c709trll.values = true := by
  decide +kernel
theorem c709trlr_closed : every (GhostNGram.checkLocal c709M c709S 2) c709trlr.values = true := by
  decide +kernel
theorem c709trl_closed : every (GhostNGram.checkLocal c709M c709S 2) c709trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c709trll c709trlr (by decide +kernel) c709trll_closed c709trlr_closed
theorem c709trrl_closed : every (GhostNGram.checkLocal c709M c709S 2) c709trrl.values = true := by
  decide +kernel
theorem c709trrr_closed : every (GhostNGram.checkLocal c709M c709S 2) c709trrr.values = true := by
  decide +kernel
theorem c709trr_closed : every (GhostNGram.checkLocal c709M c709S 2) c709trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12483) c709trrl c709trrr (by decide +kernel) c709trrl_closed c709trrr_closed
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12291) c709trl c709trr (by decide +kernel) c709trl_closed c709trr_closed
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 2) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 542575277
noncomputable def c710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc030fc800ec0380f1033400c00c0c303330032
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c710t⟩
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  decide +kernel
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 542583277
noncomputable def c711tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x31cc03030cccc330f030000c03030cc0c0300c
noncomputable def c711tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd0033700cd30337000d003c700f100034c00d
noncomputable def c711tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c711tll c711tlr
noncomputable def c711trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f2003cb00f2303c83032000cb0032300cb3032
noncomputable def c711trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33003c000cc0030c00cc00e30fc8000ec00380003
noncomputable def c711tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c711trl c711trr
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c711t⟩
theorem c711tll_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tll.values = true := by
  decide +kernel
theorem c711tlr_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tlr.values = true := by
  decide +kernel
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c711tll c711tlr (by decide +kernel) c711tll_closed c711tlr_closed
theorem c711trl_closed : every (GhostNGram.checkLocal c711M c711S 2) c711trl.values = true := by
  decide +kernel
theorem c711trr_closed : every (GhostNGram.checkLocal c711M c711S 2) c711trr.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c711trl c711trr (by decide +kernel) c711trl_closed c711trr_closed
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 2) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 542591277
noncomputable def c712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300c3f2003b00e03c40cd00c0c303330032
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c712t⟩
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  decide +kernel
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 542615277
noncomputable def c713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03c0383f2003b30e0334ccc03c433000c0c303cc0032
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c713t⟩
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  decide +kernel
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 542623277
noncomputable def c714tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc03330cccc03c30000c03030cc0c33c30
noncomputable def c714tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc333c0c0cc333ff0cc3c33cf0ccfc3300c
noncomputable def c714tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212784) c714tlll c714tllr
noncomputable def c714tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc733cccff303ccccfc3030cccc3333ccc
noncomputable def c714tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33334c0cd0333400f1cccc43f31cfcc400cd
noncomputable def c714tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c714tlrl c714tlrr
noncomputable def c714tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c714tll c714tlr
noncomputable def c714trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c8c33233cc80c3233f340032300c8cc32
noncomputable def c714trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33038c00e03038cff2333c803f230fc8000e
noncomputable def c714trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c714trll c714trlr
noncomputable def c714trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc0f33030fc0c03030f00f3c030cc0c300333f38000333338cf0e303380cce30f3b3003
noncomputable def c714tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c714trl c714trr
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c714t⟩
theorem c714tlll_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tlll.values = true := by
  decide +kernel
theorem c714tllr_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tllr.values = true := by
  decide +kernel
theorem c714tll_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212784) c714tlll c714tllr (by decide +kernel) c714tlll_closed c714tllr_closed
theorem c714tlrl_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tlrl.values = true := by
  decide +kernel
theorem c714tlrr_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tlrr.values = true := by
  decide +kernel
theorem c714tlr_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c714tlrl c714tlrr (by decide +kernel) c714tlrl_closed c714tlrr_closed
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c714tll c714tlr (by decide +kernel) c714tll_closed c714tlr_closed
theorem c714trll_closed : every (GhostNGram.checkLocal c714M c714S 2) c714trll.values = true := by
  decide +kernel
theorem c714trlr_closed : every (GhostNGram.checkLocal c714M c714S 2) c714trlr.values = true := by
  decide +kernel
theorem c714trl_closed : every (GhostNGram.checkLocal c714M c714S 2) c714trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c714trll c714trlr (by decide +kernel) c714trll_closed c714trlr_closed
theorem c714trr_closed : every (GhostNGram.checkLocal c714M c714S 2) c714trr.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c714trl c714trr (by decide +kernel) c714trl_closed c714trr_closed
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 2) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 542631277
noncomputable def c715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34fcc03c40cd33c0ff000c0c303cc0ccc
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f3ce000cc03c03b30e0cc83f2003b0ce
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c715t⟩
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 542639277
noncomputable def c716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300c303cc3800ec03800300c80f10334f3000c0c3033303f2
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c716t⟩
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  decide +kernel
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 542655277
noncomputable def c717tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f430cc003c4300c000c03030cc0c3300c
noncomputable def c717tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc00c00030c00c000e000c8c03200fc8c00e
noncomputable def c717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c717tl c717tr
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c717t⟩
theorem c717tl_closed : every (GhostNGram.checkLocal c717M c717S 2) c717tl.values = true := by
  decide +kernel
theorem c717tr_closed : every (GhostNGram.checkLocal c717M c717S 2) c717tr.values = true := by
  decide +kernel
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 2) c717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c717tl c717tr (by decide +kernel) c717tl_closed c717tr_closed
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 542695277
noncomputable def c718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3f300f10fc43f000c0c303cc0ccc
noncomputable def c718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03cf38003300f30e0fc800ec03b0ce
noncomputable def c718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c718tl c718tr
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c718t⟩
theorem c718tl_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tl.values = true := by
  decide +kernel
theorem c718tr_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tr.values = true := by
  decide +kernel
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c718tl c718tr (by decide +kernel) c718tl_closed c718tr_closed
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 542703277
noncomputable def c719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3203c43f103f4ccc00c0c303cc0fcc
noncomputable def c719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c003300f0ce003b00ecc3b3ce
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c719t⟩
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tl.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tr.values = true := by
  decide +kernel
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 542711277
noncomputable def c720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300c3f2003b00e03c40fd00c0c303330032
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c720t⟩
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  decide +kernel
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 542719277
noncomputable def c721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd00c8fcc03c40fd33c0ff000c0c303cc0ccc
noncomputable def c721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c003300cf03cc3b0ce0fc800ec03b3ce
noncomputable def c721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c721tl c721tr
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c721t⟩
theorem c721tl_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tl.values = true := by
  decide +kernel
theorem c721tr_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tr.values = true := by
  decide +kernel
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c721tl c721tr (by decide +kernel) c721tl_closed c721tr_closed
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 1886567277
noncomputable def c722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfc038c0303c403033303f2
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c722t⟩
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  decide +kernel
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 5726567277
noncomputable def c723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c003300c3f200c0ccc03c700e
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c723t⟩
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  decide +kernel
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 8286567277
noncomputable def c724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfc038c0303c403033303f2
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c724t⟩
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  decide +kernel
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 12126567277
noncomputable def c725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c003300c3f200c0ccc03c700e
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c725t⟩
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  decide +kernel
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 15966567277
noncomputable def c726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30300fc003cc380ce300c0f10fc8c3100c0ccc3cc700e
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c726t⟩
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  decide +kernel
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 18526567277
noncomputable def c727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3fc038c0303c403033303f2
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c727t⟩
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  decide +kernel
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 21086567277
noncomputable def c728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0c03fcf3b30ec338c030fc80f10fc4ccc00c00f03f3300e
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c728t⟩
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  decide +kernel
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 22366567277
noncomputable def c729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3fc038c0303c403033303f2
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c729t⟩
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  decide +kernel
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 24926567277
noncomputable def c730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fc003300c3030fcb00e00c0ccc03c730e
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c730t⟩
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  decide +kernel
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 734615277
noncomputable def c731tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3cc0cf30fccc333303ccc00f3030cc00330c0cc0f030000c33030fc0c03330
noncomputable def c731tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300ccc0333ff03cfc03ff03ffc0fcf00cfc3ff30cfcc0ff303c3c333f0
noncomputable def c731tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16176) c731tlll c731tllr
noncomputable def c731tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cc0f33030cc0fc333f0ccc3300f0cc3c30330cc0c30c30cccc30cf0c
noncomputable def c731tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf130334ccf1033c70cf10f3c73fcc003c733cc3f33033cc0ff3300f1
noncomputable def c731tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212172) c731tlrl c731tlrr
noncomputable def c731tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c731tll c731tlr
noncomputable def c731trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fcd33f3733cd3f33433cd03f34cccd0f3340ccdcc334f0cdc33373ccd
noncomputable def c731trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f2ccfcb03f2333c803f230fc8c0f2033c800f2cff34c032c03cb0cf2
noncomputable def c731trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c731trll c731trlr
noncomputable def c731trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303ce30f38cccef3c38c0ce00f38c30ef0c38c00ec3fc8cff2f0038cf0e
noncomputable def c731trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33cfccf0f33ccccc0f3333ccf3c333f0ccf0330c0cf30330f0cc3333
noncomputable def c731trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c731trrl c731trrr
noncomputable def c731tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c731trl c731trr
noncomputable def c731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c731tl c731tr
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0x3f30ccc00), c731t⟩
theorem c731tlll_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tlll.values = true := by
  decide +kernel
theorem c731tllr_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tllr.values = true := by
  decide +kernel
theorem c731tll_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16176) c731tlll c731tllr (by decide +kernel) c731tlll_closed c731tllr_closed
theorem c731tlrl_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tlrl.values = true := by
  decide +kernel
theorem c731tlrr_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tlrr.values = true := by
  decide +kernel
theorem c731tlr_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212172) c731tlrl c731tlrr (by decide +kernel) c731tlrl_closed c731tlrr_closed
theorem c731tl_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c731tll c731tlr (by decide +kernel) c731tll_closed c731tlr_closed
theorem c731trll_closed : every (GhostNGram.checkLocal c731M c731S 2) c731trll.values = true := by
  decide +kernel
theorem c731trlr_closed : every (GhostNGram.checkLocal c731M c731S 2) c731trlr.values = true := by
  decide +kernel
theorem c731trl_closed : every (GhostNGram.checkLocal c731M c731S 2) c731trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c731trll c731trlr (by decide +kernel) c731trll_closed c731trlr_closed
theorem c731trrl_closed : every (GhostNGram.checkLocal c731M c731S 2) c731trrl.values = true := by
  decide +kernel
theorem c731trrr_closed : every (GhostNGram.checkLocal c731M c731S 2) c731trrr.values = true := by
  decide +kernel
theorem c731trr_closed : every (GhostNGram.checkLocal c731M c731S 2) c731trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c731trrl c731trrr (by decide +kernel) c731trrl_closed c731trrr_closed
theorem c731tr_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c731trl c731trr (by decide +kernel) c731trl_closed c731trr_closed
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 2) c731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c731tl c731tr (by decide +kernel) c731tl_closed c731tr_closed
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
