import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part075
noncomputable def c660M : Machine 4 := unpackMachine4 2231903207
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf340f313fcc4003100003c000f0f00f031
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc3c3cf33c03c03330330830fe0f3f830f3
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 2) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 2) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 2) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 2231943207
noncomputable def c661tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f7f03d0c3f4f0fd3c0c7f03100003c000000c4f03d
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03ff0fe00ccc30f30030830fe0cff4f3fdfcff4f0fe
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c661t⟩
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 2) c661tl.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 2) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 2) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 2231951207
noncomputable def c662t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03c30fe00ccc30f33c0c403fd00003c000000c400c2
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c662t⟩
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 2) c662t.values = true := by
  decide +kernel
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 2231975207
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff31000c4f03103cc40fc000003c000f0f03cfc0
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0f0c3cc3cf33c03c3cfe003080cc20c3f80333
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 2) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 2) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 2) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 2238247327
noncomputable def c664tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c400cc000c4030000003c000f3003c300
noncomputable def c664tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3cf00f3f03c03333f0c400c20c3f830f3
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c664t⟩
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 2) c664tl.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 2) c664tr.values = true := by
  decide +kernel
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 2) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 2238247527
noncomputable def c665tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc400313c0c40f31f0f0000fc00003c00000f000cfc
noncomputable def c665tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0f3ccf00f3fc3c03330330830fe0f3f830f3
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c665t⟩
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tl.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tr.values = true := by
  decide +kernel
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 2) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 3457455227
noncomputable def c666tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c43cc000000c0330031
noncomputable def c666tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08cc2f3080c2c0370cdcf370c2
noncomputable def c666tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c666tll c666tlr
noncomputable def c666trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3333cf3333f0bfc20cccf33
noncomputable def c666trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33f30fffcfc0f0c3cf0f
noncomputable def c666tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c666trl c666trr
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c666t⟩
theorem c666tll_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tll.values = true := by
  decide +kernel
theorem c666tlr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tlr.values = true := by
  decide +kernel
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c666tll c666tlr (by decide +kernel) c666tll_closed c666tlr_closed
theorem c666trl_closed : every (GhostNGram.checkLocal c666M c666S 1) c666trl.values = true := by
  decide +kernel
theorem c666trr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666trr.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c666trl c666trr (by decide +kernel) c666trl_closed c666trr_closed
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 3457455247
noncomputable def c667tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c43cc000000c0330031
noncomputable def c667tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc2cf340c2c30b0cd003700d03343cd
noncomputable def c667tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c667tll c667tlr
noncomputable def c667trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3ccccf33fccffc20f0b3c23f08333
noncomputable def c667trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33c30f3fcfff3f03f30f
noncomputable def c667tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c667trl c667trr
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c667t⟩
theorem c667tll_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tll.values = true := by
  decide +kernel
theorem c667tlr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tlr.values = true := by
  decide +kernel
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c667tll c667tlr (by decide +kernel) c667tll_closed c667tlr_closed
theorem c667trl_closed : every (GhostNGram.checkLocal c667M c667S 1) c667trl.values = true := by
  decide +kernel
theorem c667trr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667trr.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c667trl c667trr (by decide +kernel) c667trl_closed c667trr_closed
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 3457455267
noncomputable def c668tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2eb5d624a52000120c09b800bd4a941c0000c080000045302001205d7589379000b8550270002eba4000000228100000000402f28000072c4de4000162400c0175ae9
noncomputable def c668tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1205eb17c004aeb5beb0000baeb09ef2800066bb026e05d655c09b8002917941a0002e6c00008a64836dd2000120e0db800048300015ae920c0048045b9b
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3200958596227) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x175a8175001601140010000), (unpackWindows 10 3 5 0x20db81374de57942506b6e9ba5294a40048000), c668t⟩
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tl.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tr.values = true := by
  decide +kernel
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 2) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3200958596227) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 3457455287
noncomputable def c669tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f100340f1c3c43f10f30031000000c0333031
noncomputable def c669tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf08cc2f3083c2cf340c203370cd0f370c2
noncomputable def c669tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c669tll c669tlr
noncomputable def c669trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf33fccf33fccccf3f0cc333ff0803330cf333
noncomputable def c669trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c0cff33c3cfcc3cf0f003fc0f0c3ff0f
noncomputable def c669tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c669trl c669trr
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c669t⟩
theorem c669tll_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tll.values = true := by
  decide +kernel
theorem c669tlr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tlr.values = true := by
  decide +kernel
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c669tll c669tlr (by decide +kernel) c669tll_closed c669tlr_closed
theorem c669trl_closed : every (GhostNGram.checkLocal c669M c669S 1) c669trl.values = true := by
  decide +kernel
theorem c669trr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669trr.values = true := by
  decide +kernel
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c669trl c669trr (by decide +kernel) c669trl_closed c669trr_closed
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 3457455347
noncomputable def c670tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c40cc0f300310f0000c0000300030030c
noncomputable def c670tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b30dc3373cd0fc73f1ccc40f1c3c700d
noncomputable def c670tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c670tll c670tlr
noncomputable def c670trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33cf08fc2330bcc20f0bfc2
noncomputable def c670trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccff03c30ff3ccff3ffcf30f
noncomputable def c670tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c670trl c670trr
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c670t⟩
theorem c670tll_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tll.values = true := by
  decide +kernel
theorem c670tlr_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tlr.values = true := by
  decide +kernel
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c670tll c670tlr (by decide +kernel) c670tll_closed c670tlr_closed
theorem c670trl_closed : every (GhostNGram.checkLocal c670M c670S 1) c670trl.values = true := by
  decide +kernel
theorem c670trr_closed : every (GhostNGram.checkLocal c670M c670S 1) c670trr.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c670trl c670trr (by decide +kernel) c670trl_closed c670trr_closed
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 3457455367
noncomputable def c671tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc73310f30031c0c400c0c300c000003000f000cc
noncomputable def c671tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc080c2000b0020c0b30dc3373f1c3c43f1c0373cd
noncomputable def c671tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c671tll c671tlr
noncomputable def c671trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf333c0ccc33f0ccfc2ff083c2330bcc2cf08033
noncomputable def c671trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcfcc3cf0ffc3fff3f03fcf3fccccf33fcc30f
noncomputable def c671tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c671trl c671trr
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c671t⟩
theorem c671tll_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tll.values = true := by
  decide +kernel
theorem c671tlr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tlr.values = true := by
  decide +kernel
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c671tll c671tlr (by decide +kernel) c671tll_closed c671tlr_closed
theorem c671trl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671trl.values = true := by
  decide +kernel
theorem c671trr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671trr.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c671trl c671trr (by decide +kernel) c671trl_closed c671trr_closed
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 3457455387
noncomputable def c672tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f10f30031000000c0333031
noncomputable def c672tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2f3083c2cf0b0c2c3373cd0308cc2
noncomputable def c672tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c672tll c672tlr
noncomputable def c672trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3ccccf33fccfc3300cf03330cc333
noncomputable def c672trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33c30f3fcfff3f03f30f
noncomputable def c672tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c672trl c672trr
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c672t⟩
theorem c672tll_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tll.values = true := by
  decide +kernel
theorem c672tlr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tlr.values = true := by
  decide +kernel
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c672tll c672tlr (by decide +kernel) c672tll_closed c672tlr_closed
theorem c672trl_closed : every (GhostNGram.checkLocal c672M c672S 1) c672trl.values = true := by
  decide +kernel
theorem c672trr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672trr.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c672trl c672trr (by decide +kernel) c672trl_closed c672trr_closed
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 3457455467
noncomputable def c673tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xfe64002e17655d0005bf14e640016177f99000585d4e64002e17400000022814e64000162732800007ac000000004033280000794ae640000a065060000b99
noncomputable def c673tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xfe645bdf9a80002ef7e6accaa02df9a80048177e6a4e645bdf9ab3280017e329572001792a5078000302ccb402defc400d0177bf100000114c0809c800be4a
noncomputable def c673tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42144414705) c673tll c673tlr
noncomputable def c673trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xfe645bf355e55c800095f02737bf3f2f3fcdefcfcb4e645bf355f328000663f4e640bf2b0c0048045c9b00017bf120c09c80029170000bbf349ff9902fcac3
noncomputable def c673trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4e7ebbdf3cff9faef7cf34e7e5bdf3cff9f96f7cf30012bbdf3cc004817cd67ccaa005f3cf3fc817795fcff202de57c09c817795fccaa02f359c00496f7cf3
noncomputable def c673tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42010900831) c673trl c673trr
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 9069699) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x177b96f702ee02dc00b800b008a00140010000), (unpackWindows 11 3 5 0x1fcfd39fe7f9957204e732aff324e6599400048000), c673t⟩
theorem c673tll_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tll.values = true := by
  decide +kernel
theorem c673tlr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tlr.values = true := by
  decide +kernel
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42144414705) c673tll c673tlr (by decide +kernel) c673tll_closed c673tlr_closed
theorem c673trl_closed : every (GhostNGram.checkLocal c673M c673S 2) c673trl.values = true := by
  decide +kernel
theorem c673trr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673trr.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42010900831) c673trl c673trr (by decide +kernel) c673trl_closed c673trr_closed
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 2) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 9069699) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 3457455487
noncomputable def c674tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f10ff0031000003c03f3031
noncomputable def c674tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2f3083c2cf0b0c2c3373cd0308cc2
noncomputable def c674tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c674tll c674tlr
noncomputable def c674trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3ccccf3330cfc330ccff33
noncomputable def c674trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0ff03c30fcc3ff0f
noncomputable def c674tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c674trl c674trr
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c674t⟩
theorem c674tll_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tll.values = true := by
  decide +kernel
theorem c674tlr_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tlr.values = true := by
  decide +kernel
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c674tll c674tlr (by decide +kernel) c674tll_closed c674tlr_closed
theorem c674trl_closed : every (GhostNGram.checkLocal c674M c674S 1) c674trl.values = true := by
  decide +kernel
theorem c674trr_closed : every (GhostNGram.checkLocal c674M c674S 1) c674trr.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c674trl c674trr (by decide +kernel) c674trl_closed c674trr_closed
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 3457455547
noncomputable def c675tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c43fc000003c03f0031
noncomputable def c675tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08cc2f3080c2c0370cdcf370c2
noncomputable def c675tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c675tll c675tlr
noncomputable def c675trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3333cf3333f0bfc20cccf33
noncomputable def c675trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33f30fffcfc0f0c3cf0f
noncomputable def c675tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c675trl c675trr
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c675t⟩
theorem c675tll_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tll.values = true := by
  decide +kernel
theorem c675tlr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tlr.values = true := by
  decide +kernel
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c675tll c675tlr (by decide +kernel) c675tll_closed c675tlr_closed
theorem c675trl_closed : every (GhostNGram.checkLocal c675M c675S 1) c675trl.values = true := by
  decide +kernel
theorem c675trr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675trr.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c675trl c675trr (by decide +kernel) c675trl_closed c675trr_closed
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 3457455567
noncomputable def c676tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c43fc000003c03f0031
noncomputable def c676tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08cc2f3080c2c0370cdcf370c2
noncomputable def c676tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c676tll c676tlr
noncomputable def c676trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3333cf3333f0bfc20cccf33
noncomputable def c676trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33f30fffcfc0f0c3cf0f
noncomputable def c676tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c676trl c676trr
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c676t⟩
theorem c676tll_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tll.values = true := by
  decide +kernel
theorem c676tlr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tlr.values = true := by
  decide +kernel
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c676tll c676tlr (by decide +kernel) c676tll_closed c676tlr_closed
theorem c676trl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676trl.values = true := by
  decide +kernel
theorem c676trr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676trr.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c676trl c676trr (by decide +kernel) c676trl_closed c676trr_closed
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 3457455587
noncomputable def c677tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f10ff0031000003c03f3031
noncomputable def c677tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff083c2cf08fc2c308cc2c3373cd030bcc2
noncomputable def c677tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c677tll c677tlr
noncomputable def c677trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcfcf30fcf3f303cf0f3ccccf33fccccf3
noncomputable def c677trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfcc3cf0f303fc0f0c3ff0f
noncomputable def c677tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c677trl c677trr
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c677t⟩
theorem c677tll_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tll.values = true := by
  decide +kernel
theorem c677tlr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tlr.values = true := by
  decide +kernel
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c677tll c677tlr (by decide +kernel) c677tll_closed c677tlr_closed
theorem c677trl_closed : every (GhostNGram.checkLocal c677M c677S 1) c677trl.values = true := by
  decide +kernel
theorem c677trr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677trr.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c677trl c677trr (by decide +kernel) c677trl_closed c677trr_closed
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 3492671207
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1205dfdc80002ef7f72cc9c00022b8000004530293b4000182809c800bf4a0278002efe73270002d454e64002dd740000002281000000004024e880001004e64000162400e0177bf9
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3327000caeb0012bbdf3ec09c817795f0000bbfb89e4ea8000cb3001205fb99c0005efe4830272000a45dd5c8000483ca52000120eb9480004830000229920c0048045c9b
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1276813247619) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x177b8177001601140010000), (unpackWindows 10 3 5 0x1d5c813993aa9ccb3275729ca5294a40048000), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 2) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1276813247619) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 3457495227
noncomputable def c679tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303c7c0f1f0cc7c031f30c7cf3100030f3003fc000c0000000f0003f0000031
noncomputable def c679tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c30df3c37cc0df0034300d0f0340ff133fc4c3f1f33c403f1f0fc7cff1
noncomputable def c679tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c679tll c679tlr
noncomputable def c679trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccc30f33ff080fc20ff0803330cf08f0c23f30bcfcdf3337c3cd00308f3c2
noncomputable def c679trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cf3ff3cf0cf0fc3cff0f3f33c330f3cc3cf00f0cfcc3ff33f03c0f0f
noncomputable def c679tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c679trl c679trr
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c679t⟩
theorem c679tll_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tll.values = true := by
  decide +kernel
theorem c679tlr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tlr.values = true := by
  decide +kernel
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c679tll c679tlr (by decide +kernel) c679tll_closed c679tlr_closed
theorem c679trl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679trl.values = true := by
  decide +kernel
theorem c679trr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679trr.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c679trl c679trr (by decide +kernel) c679trl_closed c679trr_closed
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 2) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 3457495247
noncomputable def c680tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310030c0cf030f000000c00f003f00
noncomputable def c680tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dcfc400dc0370f10cc733103c43f1
noncomputable def c680tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c680tll c680tlr
noncomputable def c680trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc2f3083c23f080c2cc370cdcf34cc2
noncomputable def c680trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c30f33ccff3f03cf0f
noncomputable def c680tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c680trl c680trr
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c680t⟩
theorem c680tll_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tll.values = true := by
  decide +kernel
theorem c680tlr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tlr.values = true := by
  decide +kernel
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c680tll c680tlr (by decide +kernel) c680tll_closed c680tlr_closed
theorem c680trl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680trl.values = true := by
  decide +kernel
theorem c680trr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680trr.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c680trl c680trr (by decide +kernel) c680trl_closed c680trr_closed
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 3457495267
noncomputable def c681tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc40f1f030031c0c7f000033c000000c003c00c0c
noncomputable def c681tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2c00b30dc3373cdc034c0d0fc73f10037c0d
noncomputable def c681tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c681tll c681tlr
noncomputable def c681trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c330ccffc200ccc33f3083c2cc080c23308fc2
noncomputable def c681trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3c30f3c3ff0f3fcfff3fccccf3f3cfc0f
noncomputable def c681tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c681trl c681trr
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c681t⟩
theorem c681tll_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tll.values = true := by
  decide +kernel
theorem c681tlr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tlr.values = true := by
  decide +kernel
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c681tll c681tlr (by decide +kernel) c681tll_closed c681tlr_closed
theorem c681trl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681trl.values = true := by
  decide +kernel
theorem c681trr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681trr.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c681trl c681trr (by decide +kernel) c681trl_closed c681trr_closed
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 3457495287
noncomputable def c682tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc00f300fcc00fc0000000f000fc003fc00
noncomputable def c682tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc033300c3c033c00c00033000c30030300c
noncomputable def c682tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261888) c682tllll c682tlllr
noncomputable def c682tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c4c0f1f03c7c331c00c7c031f30c7cf31
noncomputable def c682tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fc70ff133fc7c3f100fc703f130fc40ff1
noncomputable def c682tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c682tllrl c682tllrr
noncomputable def c682tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c682tlll c682tllr
noncomputable def c682tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0343c0dcf037f00d0c037300d3c037cc0d
noncomputable def c682tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc030bcfcd0030bcccdf0c37cf0df0337c3cd
noncomputable def c682tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261133) c682tlrll c682tlrlr
noncomputable def c682tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf0833c2ccf08fcc2f0308f0c2fc30bfcc2
noncomputable def c682tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff0b3fc23ff0bcfc203f0b0fc233f083fc2
noncomputable def c682tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259010) c682tlrrl c682tlrrr
noncomputable def c682tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c682tlrl c682tlrr
noncomputable def c682tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c682tll c682tlr
noncomputable def c682trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ccf033fc0cc3033c00ccc033f00cf3033
noncomputable def c682trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ccffc3300ccf3c33330cfcc330f0ccfc33
noncomputable def c682trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199731) c682trlll c682trllr
noncomputable def c682trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ccc0f33c3cccf333f0ccc3333ccccff333
noncomputable def c682trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cf30f33c3cfff330fccf3f333fccc30f3
noncomputable def c682trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249651) c682trlrl c682trlrr
noncomputable def c682trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49971) c682trll c682trlr
noncomputable def c682trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffccf3f3fcfcc33f3cf3ccfcf3ff3cf33f3
noncomputable def c682trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3ffc0f0cc3ff00f3ffcffff33c03cfc0f
noncomputable def c682trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212979) c682trrll c682trrlr
noncomputable def c682trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc3c3f0fcfc3ccf0ffcc3c0f0fc3c3fcf0f
noncomputable def c682trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff3ff3cf3ff3ffccf3c33ff0cf3f33cf3cf
noncomputable def c682trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261903) c682trrrl c682trrrr
noncomputable def c682trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62223) c682trrl c682trrr
noncomputable def c682tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c682trl c682trr
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c682t⟩
theorem c682tllll_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tllll.values = true := by
  decide +kernel
theorem c682tlllr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tlllr.values = true := by
  decide +kernel
theorem c682tlll_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261888) c682tllll c682tlllr (by decide +kernel) c682tllll_closed c682tlllr_closed
theorem c682tllrl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tllrl.values = true := by
  decide +kernel
theorem c682tllrr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tllrr.values = true := by
  decide +kernel
theorem c682tllr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c682tllrl c682tllrr (by decide +kernel) c682tllrl_closed c682tllrr_closed
theorem c682tll_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c682tlll c682tllr (by decide +kernel) c682tlll_closed c682tllr_closed
theorem c682tlrll_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tlrll.values = true := by
  decide +kernel
theorem c682tlrlr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tlrlr.values = true := by
  decide +kernel
theorem c682tlrl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261133) c682tlrll c682tlrlr (by decide +kernel) c682tlrll_closed c682tlrlr_closed
theorem c682tlrrl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tlrrl.values = true := by
  decide +kernel
theorem c682tlrrr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tlrrr.values = true := by
  decide +kernel
theorem c682tlrr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259010) c682tlrrl c682tlrrr (by decide +kernel) c682tlrrl_closed c682tlrrr_closed
theorem c682tlr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c682tlrl c682tlrr (by decide +kernel) c682tlrl_closed c682tlrr_closed
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c682tll c682tlr (by decide +kernel) c682tll_closed c682tlr_closed
theorem c682trlll_closed : every (GhostNGram.checkLocal c682M c682S 2) c682trlll.values = true := by
  decide +kernel
theorem c682trllr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682trllr.values = true := by
  decide +kernel
theorem c682trll_closed : every (GhostNGram.checkLocal c682M c682S 2) c682trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199731) c682trlll c682trllr (by decide +kernel) c682trlll_closed c682trllr_closed
theorem c682trlrl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682trlrl.values = true := by
  decide +kernel
theorem c682trlrr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682trlrr.values = true := by
  decide +kernel
theorem c682trlr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249651) c682trlrl c682trlrr (by decide +kernel) c682trlrl_closed c682trlrr_closed
theorem c682trl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49971) c682trll c682trlr (by decide +kernel) c682trll_closed c682trlr_closed
theorem c682trrll_closed : every (GhostNGram.checkLocal c682M c682S 2) c682trrll.values = true := by
  decide +kernel
theorem c682trrlr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682trrlr.values = true := by
  decide +kernel
theorem c682trrl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212979) c682trrll c682trrlr (by decide +kernel) c682trrll_closed c682trrlr_closed
theorem c682trrrl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682trrrl.values = true := by
  decide +kernel
theorem c682trrrr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682trrrr.values = true := by
  decide +kernel
theorem c682trrr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261903) c682trrrl c682trrrr (by decide +kernel) c682trrrl_closed c682trrrr_closed
theorem c682trr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62223) c682trrl c682trrr (by decide +kernel) c682trrl_closed c682trrr_closed
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c682trl c682trr (by decide +kernel) c682trl_closed c682trr_closed
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 2) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 3457495327
noncomputable def c683tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310030c0cf030f000000c00f003f00
noncomputable def c683tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303400dc0343f1ccc40f1c3c73f1
noncomputable def c683tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c683tll c683tlr
noncomputable def c683trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc2f3083c23f080c2cc370cdcf34cc2
noncomputable def c683trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c30f33ccff3f03cf0f
noncomputable def c683tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c683trl c683trr
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c683t⟩
theorem c683tll_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tll.values = true := by
  decide +kernel
theorem c683tlr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tlr.values = true := by
  decide +kernel
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c683tll c683tlr (by decide +kernel) c683tll_closed c683tlr_closed
theorem c683trl_closed : every (GhostNGram.checkLocal c683M c683S 1) c683trl.values = true := by
  decide +kernel
theorem c683trr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683trr.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c683trl c683trr (by decide +kernel) c683trl_closed c683trr_closed
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 3457495347
noncomputable def c684tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310030c0cf030f000000c00f003f00
noncomputable def c684tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303400dc0343f1ccc40f1c3c73f1
noncomputable def c684tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c684tll c684tlr
noncomputable def c684trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc2f3083c23f080c2cc370cdcf34cc2
noncomputable def c684trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c30f33ccff3f03cf0f
noncomputable def c684tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c684trl c684trr
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c684t⟩
theorem c684tll_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tll.values = true := by
  decide +kernel
theorem c684tlr_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tlr.values = true := by
  decide +kernel
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c684tll c684tlr (by decide +kernel) c684tll_closed c684tlr_closed
theorem c684trl_closed : every (GhostNGram.checkLocal c684M c684S 1) c684trl.values = true := by
  decide +kernel
theorem c684trr_closed : every (GhostNGram.checkLocal c684M c684S 1) c684trr.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c684trl c684trr (by decide +kernel) c684trl_closed c684trr_closed
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 3457495387
noncomputable def c685tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30310cc4c0cf0300313c03f000000c00f00000c
noncomputable def c685tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cdcf34c0df03730dcfc400d03c70f10fc700d
noncomputable def c685tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c685tll c685tlr
noncomputable def c685trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fcccc33f0cc3333f0bfc2330bcc20f08033
noncomputable def c685trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3c30f3c3ff0f003cc0ff3ccff3ffcfc0f
noncomputable def c685tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c685trl c685trr
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c685t⟩
theorem c685tll_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tll.values = true := by
  decide +kernel
theorem c685tlr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tlr.values = true := by
  decide +kernel
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c685tll c685tlr (by decide +kernel) c685tll_closed c685tlr_closed
theorem c685trl_closed : every (GhostNGram.checkLocal c685M c685S 1) c685trl.values = true := by
  decide +kernel
theorem c685trr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685trr.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c685trl c685trr (by decide +kernel) c685trl_closed c685trr_closed
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 3457495427
noncomputable def c686tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3100f0c3cf0f0f000000c00f003f00
noncomputable def c686tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303400dc0343f1ccc40f1c3c73f1
noncomputable def c686tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c686tll c686tlr
noncomputable def c686trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc2f3083c23f080c2cc370cdcf34cc2
noncomputable def c686trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c30f33ccff3f03cf0f
noncomputable def c686tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c686trl c686trr
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c686t⟩
theorem c686tll_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tll.values = true := by
  decide +kernel
theorem c686tlr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tlr.values = true := by
  decide +kernel
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c686tll c686tlr (by decide +kernel) c686tll_closed c686tlr_closed
theorem c686trl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686trl.values = true := by
  decide +kernel
theorem c686trr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686trr.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c686trl c686trr (by decide +kernel) c686trl_closed c686trr_closed
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 3457495467
noncomputable def c687tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30310cc4c3cf0f00313c03f000000c00f00003c
noncomputable def c687tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334c0df03730dcfc400d03c70f10fc700d
noncomputable def c687tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c687tll c687tlr
noncomputable def c687trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0bcc20f08fc2fc080c2300bc023c08cc2
noncomputable def c687trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf303fc0f33ccff3003c30f
noncomputable def c687tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c687trl c687trr
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c687t⟩
theorem c687tll_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tll.values = true := by
  decide +kernel
theorem c687tlr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tlr.values = true := by
  decide +kernel
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c687tll c687tlr (by decide +kernel) c687tll_closed c687tlr_closed
theorem c687trl_closed : every (GhostNGram.checkLocal c687M c687S 1) c687trl.values = true := by
  decide +kernel
theorem c687trr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687trr.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c687trl c687trr (by decide +kernel) c687trl_closed c687trr_closed
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 3457495487
noncomputable def c688tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4c3cf0f00313c03f000000c00f00003c
noncomputable def c688tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334c0df03730dcfc400d03c70f10fc700d
noncomputable def c688tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c688tll c688tlr
noncomputable def c688trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc33f0cc3330f08fc20308cc2f30bfc2
noncomputable def c688trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccfffcfc0f33cfcf33fcc30f
noncomputable def c688tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c688trl c688trr
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c688t⟩
theorem c688tll_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tll.values = true := by
  decide +kernel
theorem c688tlr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tlr.values = true := by
  decide +kernel
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c688tll c688tlr (by decide +kernel) c688tll_closed c688tlr_closed
theorem c688trl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688trl.values = true := by
  decide +kernel
theorem c688trr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688trr.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c688trl c688trr (by decide +kernel) c688trl_closed c688trr_closed
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 3457495527
noncomputable def c689tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3c03f03c000f0c3c3c03f000000c00f0000c0
noncomputable def c689tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10fc4331ccc40f1fff0031f3f03fc3ff3031
noncomputable def c689tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c689tll c689tlr
noncomputable def c689trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc20f0b3cd0308cc2f03730d003700d30370cd
noncomputable def c689trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf3fcfc0fff0833333cc30f
noncomputable def c689tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c689trl c689trr
noncomputable def c689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c689tl c689tr
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c689t⟩
theorem c689tll_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tll.values = true := by
  decide +kernel
theorem c689tlr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tlr.values = true := by
  decide +kernel
theorem c689tl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c689tll c689tlr (by decide +kernel) c689tll_closed c689tlr_closed
theorem c689trl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689trl.values = true := by
  decide +kernel
theorem c689trr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689trr.values = true := by
  decide +kernel
theorem c689tr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c689trl c689trr (by decide +kernel) c689trl_closed c689trr_closed
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c689tl c689tr (by decide +kernel) c689tl_closed c689tr_closed
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 3457495547
noncomputable def c690tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c3cf003c30f3c3c0c00f000000c00f003f00
noncomputable def c690tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30373f1003700d03c70f100c7031ccc43f1
noncomputable def c690tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c690tll c690tlr
noncomputable def c690trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf080c2330bcc23337ccdcc340cdc3373cd
noncomputable def c690trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf3fcfc0fff0833333cc30f
noncomputable def c690tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c690trl c690trr
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c690t⟩
theorem c690tll_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tll.values = true := by
  decide +kernel
theorem c690tlr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tlr.values = true := by
  decide +kernel
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c690tll c690tlr (by decide +kernel) c690tll_closed c690tlr_closed
theorem c690trl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690trl.values = true := by
  decide +kernel
theorem c690trr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690trr.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c690trl c690trr (by decide +kernel) c690trl_closed c690trr_closed
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 3457495567
noncomputable def c691tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03c4ccf1f3cc7cc31f0cc4c0f1000c4ff00000f0fc0000000f0003cc03c031
noncomputable def c691tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf0df03343c0d0c037cc0df0c34cff1f3fc7c3f100fc4c3f103fc7c00d
noncomputable def c691tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c691tll c691tlr
noncomputable def c691trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf330c3ccffc203f083fc200cccfcc20cf0800c2f0f37cfcd3c308f3c2
noncomputable def c691trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cf3ff3cf0cf0fc3cff0f3f33c330f3cc3cf00f0cfcc3ff33f03c0f0f
noncomputable def c691tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c691trl c691trr
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249037) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c691t⟩
theorem c691tll_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tll.values = true := by
  decide +kernel
theorem c691tlr_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tlr.values = true := by
  decide +kernel
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c691tll c691tlr (by decide +kernel) c691tll_closed c691tlr_closed
theorem c691trl_closed : every (GhostNGram.checkLocal c691M c691S 2) c691trl.values = true := by
  decide +kernel
theorem c691trr_closed : every (GhostNGram.checkLocal c691M c691S 2) c691trr.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c691trl c691trr (by decide +kernel) c691trl_closed c691trr_closed
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 2) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249037) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 3457495587
noncomputable def c692tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4c3cf0f00313c03f000000c00f00003c
noncomputable def c692tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc34c0df03430dcfc400d03c70f10fc700d
noncomputable def c692tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c692tll c692tlr
noncomputable def c692trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cffc20ccc0f3f3083c2cf340c23308fc2
noncomputable def c692trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf033cccff33cf0f303fc0f0c3ff0f
noncomputable def c692tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c692trl c692trr
noncomputable def c692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c692tl c692tr
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c692t⟩
theorem c692tll_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tll.values = true := by
  decide +kernel
theorem c692tlr_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tlr.values = true := by
  decide +kernel
theorem c692tl_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c692tll c692tlr (by decide +kernel) c692tll_closed c692tlr_closed
theorem c692trl_closed : every (GhostNGram.checkLocal c692M c692S 1) c692trl.values = true := by
  decide +kernel
theorem c692trr_closed : every (GhostNGram.checkLocal c692M c692S 1) c692trr.values = true := by
  decide +kernel
theorem c692tr_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c692trl c692trr (by decide +kernel) c692trl_closed c692trr_closed
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c692tl c692tr (by decide +kernel) c692tl_closed c692tr_closed
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 3457535267
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2eb5d624a52000120c09b800bd4a945c0000c080000045302001205d7589379000b8d50270002eba4000000228100000000402f28800072c4de4000162400c0175ae9
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1205eb17c004aeb5beb0000baeb09ef2880066bb026e05d655c09b8002917945a0002e6c00008a64836dd2000120e2db800048300015ae920c0048045b9b
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3200958596227) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x175a8175001601140010000), (unpackWindows 10 3 5 0x22db81374de57946516b6e9ba5294a40048000), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 2) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3200958596227) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 3457535327
noncomputable def c694tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc0ccc033f00cc3033c000000330003c000fc00
noncomputable def c694tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c33c30cccc33cc0ccff03c00ccc0333c0c
noncomputable def c694tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209856) c694tlll c694tllr
noncomputable def c694tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cc7c031f30c73fcccc3333cccccf300031
noncomputable def c694tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc4c3f1f0fc7ccf1303c7c0f1333c403f1
noncomputable def c694tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249649) c694tlrl c694tlrr
noncomputable def c694tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212748) c694tll c694tlr
noncomputable def c694trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33f7cf3df03f7cc3df3fc7c03d0c0f7c33d
noncomputable def c694trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff08f3c203f08fcc2f3ff400c23c30833c2
noncomputable def c694trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c694trll c694trlr
noncomputable def c694trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f03c3ff33c03c3cf300ccc0f330c3cc33f3
noncomputable def c694trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cfccf3cf3cff0f3cc3c0f0f0fc3cf0cf
noncomputable def c694trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13071) c694trrl c694trrr
noncomputable def c694tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65474) c694trl c694trr
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3f00), c694t⟩
theorem c694tlll_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tlll.values = true := by
  decide +kernel
theorem c694tllr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tllr.values = true := by
  decide +kernel
theorem c694tll_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209856) c694tlll c694tllr (by decide +kernel) c694tlll_closed c694tllr_closed
theorem c694tlrl_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tlrl.values = true := by
  decide +kernel
theorem c694tlrr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tlrr.values = true := by
  decide +kernel
theorem c694tlr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249649) c694tlrl c694tlrr (by decide +kernel) c694tlrl_closed c694tlrr_closed
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212748) c694tll c694tlr (by decide +kernel) c694tll_closed c694tlr_closed
theorem c694trll_closed : every (GhostNGram.checkLocal c694M c694S 2) c694trll.values = true := by
  decide +kernel
theorem c694trlr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694trlr.values = true := by
  decide +kernel
theorem c694trl_closed : every (GhostNGram.checkLocal c694M c694S 2) c694trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c694trll c694trlr (by decide +kernel) c694trll_closed c694trlr_closed
theorem c694trrl_closed : every (GhostNGram.checkLocal c694M c694S 2) c694trrl.values = true := by
  decide +kernel
theorem c694trrr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694trrr.values = true := by
  decide +kernel
theorem c694trr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13071) c694trrl c694trrr (by decide +kernel) c694trrl_closed c694trrr_closed
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65474) c694trl c694trr (by decide +kernel) c694trl_closed c694trr_closed
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 2) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 3457535467
noncomputable def c695tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x25d50000a5d7637540002975d5133800006c6497540000974d8dd5000025d35d513000011340000000021405d51700000a080000000000801d513000002007545c000028a0975400000d09
noncomputable def c695tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x25d0003605225d5006db818944d1000006020000000851809d5130006e03a00978000d6e05d5180006db818dd5000004db497540003536d8dd50000d4db4001e00d6db81
noncomputable def c695tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 166387033052013) c695tll c695tlr
noncomputable def c695trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x2375401b8184f00975b6e08d4c000035b81e277544c0006391c975401b8184f00001b6e0240c025d0000941700024035b81e8000035b6e07a000002146240c000900215d1b
noncomputable def c695trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x976335b6dd838dd8cd6db760c976301b6dd838dd8c06db760c000935b6dd8376374035b51bc000900d81e7700974001b51bdd8dd0006d46f00974035b51bc000901b6dd83
noncomputable def c695tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 519920516866899) c695trl c695trr
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 623783898964066) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x35b6c06db00d6c001b000340085000080000), (unpackWindows 9 3 6 0x2376325d8dd8dd00976375425d51d513000240000), c695t⟩
theorem c695tll_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tll.values = true := by
  decide +kernel
theorem c695tlr_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tlr.values = true := by
  decide +kernel
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 166387033052013) c695tll c695tlr (by decide +kernel) c695tll_closed c695tlr_closed
theorem c695trl_closed : every (GhostNGram.checkLocal c695M c695S 2) c695trl.values = true := by
  decide +kernel
theorem c695trr_closed : every (GhostNGram.checkLocal c695M c695S 2) c695trr.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 519920516866899) c695trl c695trr (by decide +kernel) c695trl_closed c695trr_closed
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 2) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 623783898964066) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 3457535527
noncomputable def c696tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333fcf03f330fcf0ff0ffc00000330003cf03303c
noncomputable def c696tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf40ff1f00f4c0f1cfff00031f00c403f1
noncomputable def c696tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249852) c696tll c696tlr
noncomputable def c696trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc0fc200cccf0c2f0ff7cffd0030833c2
noncomputable def c696trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cf0cf3cf3c330f0cfcc3ff33c03c0f0f
noncomputable def c696tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c696trl c696trr
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c696t⟩
theorem c696tll_closed : every (GhostNGram.checkLocal c696M c696S 2) c696tll.values = true := by
  decide +kernel
theorem c696tlr_closed : every (GhostNGram.checkLocal c696M c696S 2) c696tlr.values = true := by
  decide +kernel
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 2) c696tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249852) c696tll c696tlr (by decide +kernel) c696tll_closed c696tlr_closed
theorem c696trl_closed : every (GhostNGram.checkLocal c696M c696S 2) c696trl.values = true := by
  decide +kernel
theorem c696trr_closed : every (GhostNGram.checkLocal c696M c696S 2) c696trr.values = true := by
  decide +kernel
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 2) c696tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c696trl c696trr (by decide +kernel) c696trl_closed c696trr_closed
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 2) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 3457575227
noncomputable def c697tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc7c03103c30ffc000c300ccc3cf00fcc000f00f0c00000000c0033000fc0
noncomputable def c697tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0cf4333df3fc40ff133fc7c03d30fc7ccf100fc7c0f103cc4c0f1333c7c3f1
noncomputable def c697tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c697tll c697tlr
noncomputable def c697trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff08033303f0833c23cf083fc23c30bcffd0030bccfd0fcf7c0fdf0ff40cc2
noncomputable def c697trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3cffcf3c33c3f0f3fc3cfccf3cc3cf00f0cc3c33f30c3cc3cf30ffcc0f0f
noncomputable def c697tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c697trl c697trr
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249661) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c697t⟩
theorem c697tll_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tll.values = true := by
  decide +kernel
theorem c697tlr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tlr.values = true := by
  decide +kernel
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c697tll c697tlr (by decide +kernel) c697tll_closed c697tlr_closed
theorem c697trl_closed : every (GhostNGram.checkLocal c697M c697S 2) c697trl.values = true := by
  decide +kernel
theorem c697trr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697trr.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c697trl c697trr (by decide +kernel) c697trl_closed c697trr_closed
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 2) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249661) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 3457575247
noncomputable def c698tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc40cc3333cccf300fc000000c03303fc0
noncomputable def c698tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33dcfc403dc0f70f10cc733103c43f1
noncomputable def c698tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c698tll c698tlr
noncomputable def c698trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2330bcc20f0b3fd3cf7f3dc3f40c2
noncomputable def c698trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33fc0f0ccccf33fcc30f
noncomputable def c698tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c698trl c698trr
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c698t⟩
theorem c698tll_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tll.values = true := by
  decide +kernel
theorem c698tlr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tlr.values = true := by
  decide +kernel
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c698tll c698tlr (by decide +kernel) c698tll_closed c698tlr_closed
theorem c698trl_closed : every (GhostNGram.checkLocal c698M c698S 1) c698trl.values = true := by
  decide +kernel
theorem c698trr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698trr.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c698trl c698trr (by decide +kernel) c698trl_closed c698trr_closed
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 3457575287
noncomputable def c699tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c40031f00c4ffc000000f0c03cf000ccc
noncomputable def c699tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ff7c0fdf0ff4333d00fc40ff1f00f43f3d
noncomputable def c699tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c699tll c699tlr
noncomputable def c699tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cf0cf3cf3c330f3c03c030f03c3c33f303ccc30f303f08f0c200f0833c200ccc3ff3
noncomputable def c699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c699tl c699tr
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c699t⟩
theorem c699tll_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tll.values = true := by
  decide +kernel
theorem c699tlr_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tlr.values = true := by
  decide +kernel
theorem c699tl_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c699tll c699tlr (by decide +kernel) c699tll_closed c699tlr_closed
theorem c699tr_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tr.values = true := by
  decide +kernel
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 2) c699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c699tl c699tr (by decide +kernel) c699tl_closed c699tr_closed
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 3457575327
noncomputable def c700tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0c0c33fc00030c0c3303cc000003000300fc0
noncomputable def c700tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10fc4331ccc40f1f330031fc300cc3333031
noncomputable def c700tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c700tll c700tlr
noncomputable def c700trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc20f0b3fd0308cc23cf7f3dc0f433dccf70fd
noncomputable def c700trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf3fcfc0fff0833333cc30f
noncomputable def c700tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c700trl c700trr
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c700t⟩
theorem c700tll_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tll.values = true := by
  decide +kernel
theorem c700tlr_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tlr.values = true := by
  decide +kernel
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c700tll c700tlr (by decide +kernel) c700tll_closed c700tlr_closed
theorem c700trl_closed : every (GhostNGram.checkLocal c700M c700S 1) c700trl.values = true := by
  decide +kernel
theorem c700trr_closed : every (GhostNGram.checkLocal c700M c700S 1) c700trr.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c700trl c700trr (by decide +kernel) c700trl_closed c700trr_closed
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 3457575347
noncomputable def c701tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccff000cc3333cc000000c03300fc0
noncomputable def c701tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d0fc73f1c0f40f1c0c4331ccc70f1
noncomputable def c701tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c701tll c701tlr
noncomputable def c701trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2330bcc20f0b3fd3cf7f3dc3f40c2
noncomputable def c701trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33fc0f0ccccf33fcc30f
noncomputable def c701tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c701trl c701trr
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c701t⟩
theorem c701tll_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tll.values = true := by
  decide +kernel
theorem c701tlr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tlr.values = true := by
  decide +kernel
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c701tll c701tlr (by decide +kernel) c701tll_closed c701tlr_closed
theorem c701trl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701trl.values = true := by
  decide +kernel
theorem c701trr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701trr.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c701trl c701trr (by decide +kernel) c701trl_closed c701trr_closed
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 3457575367
noncomputable def c702tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x95d055554f5525740f2d53d5495d02d554f552574153cb3d5495d00002cf5525740b3cb3d5495d000b54f55000000002140402572d53de400095d554f7900025700b3de40000000000080000003de6d8240095cf2cf790095d000000b09
noncomputable def c702tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x70b5555604001c5555558100070f2d55604001c00b555810097002d55604025c3cb5558125770b3cb560573525553cb7900970000b560573523cb3cb790002553de6d75735200b3cb795cd48b54f2de495dc54f2d581
noncomputable def c702tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 39409130333) c702tll c702tlr
noncomputable def c702trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x95c0002405c00090021571b00001b606240c000055556072000002146240c00005558090300000b55581c8000900b560720095cf2d581c895cd2cf2e04a00001e6d8180802570002e0422573553cb812800092d556072
noncomputable def c702trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x24b5555e0c00095555578325734b3de49bc00092d581c5f0095cf79b358c95cd54f7926f0095d5555415c02573cb550570095cb555415c02573cb81c3700000b560709c000055581c270095c02d5415c000900b81c5f
noncomputable def c702tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 40696682267) c702trl c702trr
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2180610) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 6 0x54f78b3de3de6de6d855554b5553cb5402d55553cb54f3cb3c02cf54f2cb3cb0002c0085000080000), (unpackWindows 4 3 6 0x95c95cd000240000), c702t⟩
theorem c702tll_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tll.values = true := by
  decide +kernel
theorem c702tlr_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tlr.values = true := by
  decide +kernel
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 39409130333) c702tll c702tlr (by decide +kernel) c702tll_closed c702tlr_closed
theorem c702trl_closed : every (GhostNGram.checkLocal c702M c702S 2) c702trl.values = true := by
  decide +kernel
theorem c702trr_closed : every (GhostNGram.checkLocal c702M c702S 2) c702trr.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 40696682267) c702trl c702trr (by decide +kernel) c702trl_closed c702trr_closed
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 2) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2180610) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 3457575387
noncomputable def c703tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccff000cc3333cc000000c03300fc0
noncomputable def c703tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d0fc73f1c0f40f1c0c4331ccc70f1
noncomputable def c703tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c703tll c703tlr
noncomputable def c703trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2330bcc20f0b3fd3cf7f3dc3f40c2
noncomputable def c703trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33fc0f0ccccf33fcc30f
noncomputable def c703tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c703trl c703trr
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c703t⟩
theorem c703tll_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tll.values = true := by
  decide +kernel
theorem c703tlr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tlr.values = true := by
  decide +kernel
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c703tll c703tlr (by decide +kernel) c703tll_closed c703tlr_closed
theorem c703trl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703trl.values = true := by
  decide +kernel
theorem c703trr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703trr.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c703trl c703trr (by decide +kernel) c703trl_closed c703trr_closed
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 3457575427
noncomputable def c704tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3c3cf0fc0ff00c3c0300cc00003c00fc03cc0
noncomputable def c704tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc733103c70f100c703103f0cfcf3f0331
noncomputable def c704tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c704tll c704tlr
noncomputable def c704trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc2f30b0fdcff40c2ccf4f3d30f7c3d0cf7f3d
noncomputable def c704trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3c30f3c3ff0f33ccff33f0bfc20ccfc0f
noncomputable def c704tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c704trl c704trr
noncomputable def c704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c704tl c704tr
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c704t⟩
theorem c704tll_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tll.values = true := by
  decide +kernel
theorem c704tlr_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tlr.values = true := by
  decide +kernel
theorem c704tl_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c704tll c704tlr (by decide +kernel) c704tll_closed c704tlr_closed
theorem c704trl_closed : every (GhostNGram.checkLocal c704M c704S 1) c704trl.values = true := by
  decide +kernel
theorem c704trr_closed : every (GhostNGram.checkLocal c704M c704S 1) c704trr.values = true := by
  decide +kernel
theorem c704tr_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c704trl c704trr (by decide +kernel) c704trl_closed c704trr_closed
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c704tl c704tr (by decide +kernel) c704tl_closed c704tr_closed
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 3457575447
noncomputable def c705tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc40fc33f3cfcf300fc000000c03303fc0
noncomputable def c705tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3dcfc703d30f70f10cc733103c43f1
noncomputable def c705tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c705tll c705tlr
noncomputable def c705trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08cc2f3083c2c3f73fdccf4f3dfcf40c2
noncomputable def c705trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33fc0f0ccccf33fcc30f
noncomputable def c705tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c705trl c705trr
noncomputable def c705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c705tl c705tr
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c705t⟩
theorem c705tll_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tll.values = true := by
  decide +kernel
theorem c705tlr_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tlr.values = true := by
  decide +kernel
theorem c705tl_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c705tll c705tlr (by decide +kernel) c705tll_closed c705tlr_closed
theorem c705trl_closed : every (GhostNGram.checkLocal c705M c705S 1) c705trl.values = true := by
  decide +kernel
theorem c705trr_closed : every (GhostNGram.checkLocal c705M c705S 1) c705trr.values = true := by
  decide +kernel
theorem c705tr_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c705trl c705trr (by decide +kernel) c705trl_closed c705trr_closed
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c705tl c705tr (by decide +kernel) c705tl_closed c705tr_closed
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 3457575487
noncomputable def c706tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc40fc33f3cfcf300fc000000c03303fc0
noncomputable def c706tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333dcfc703d0cf70f10cc733103c43f1
noncomputable def c706tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c706tll c706tlr
noncomputable def c706trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc2f3083c23f080c2fcf70fdcff4cc2
noncomputable def c706trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33fc0f33ccff3303c30f
noncomputable def c706tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c706trl c706trr
noncomputable def c706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c706tl c706tr
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c706t⟩
theorem c706tll_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tll.values = true := by
  decide +kernel
theorem c706tlr_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tlr.values = true := by
  decide +kernel
theorem c706tl_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c706tll c706tlr (by decide +kernel) c706tll_closed c706tlr_closed
theorem c706trl_closed : every (GhostNGram.checkLocal c706M c706S 1) c706trl.values = true := by
  decide +kernel
theorem c706trr_closed : every (GhostNGram.checkLocal c706M c706S 1) c706trr.values = true := by
  decide +kernel
theorem c706tr_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c706trl c706trr (by decide +kernel) c706trl_closed c706trr_closed
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c706tl c706tr (by decide +kernel) c706tl_closed c706tr_closed
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 3457575527
noncomputable def c707tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3fc003f0cfcf3003c000000c03300fc0
noncomputable def c707tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f1c0c43313ff3ffc00c7331
noncomputable def c707tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c707tll c707tlr
noncomputable def c707trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf080c2330bcc2fcf70fd0cf733d3cf73fd
noncomputable def c707trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf3fcfc0fff0833333cc30f
noncomputable def c707tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c707trl c707trr
noncomputable def c707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c707tl c707tr
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c707t⟩
theorem c707tll_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tll.values = true := by
  decide +kernel
theorem c707tlr_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tlr.values = true := by
  decide +kernel
theorem c707tl_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c707tll c707tlr (by decide +kernel) c707tll_closed c707tlr_closed
theorem c707trl_closed : every (GhostNGram.checkLocal c707M c707S 1) c707trl.values = true := by
  decide +kernel
theorem c707trr_closed : every (GhostNGram.checkLocal c707M c707S 1) c707trr.values = true := by
  decide +kernel
theorem c707tr_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c707trl c707trr (by decide +kernel) c707trl_closed c707trr_closed
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c707tl c707tr (by decide +kernel) c707tl_closed c707tr_closed
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part075
