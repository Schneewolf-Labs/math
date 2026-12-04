import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part188
noncomputable def c2659M : Machine 4 := unpackMachine4 16675895457
noncomputable def c2659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4cf133f3cfcf0c433c3cf0c3c00c3c30f0f3f3c
noncomputable def c2659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe03ffcfe0ff8ffe0f08c3ef034ccdf334cfe
noncomputable def c2659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2659tl c2659tr
noncomputable def c2659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2659t⟩
theorem c2659tl_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659tl.values = true := by
  decide +kernel
theorem c2659tr_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659tr.values = true := by
  decide +kernel
theorem c2659t_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2659tl c2659tr (by decide +kernel) c2659tl_closed c2659tr_closed
noncomputable def c2659 : VerifiedNonhalting4 := ⟨c2659M,
  GhostNGram.check_neverHalts c2659M c2659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2659t_closed)⟩
noncomputable def c2660M : Machine 4 := unpackMachine4 16675895537
noncomputable def c2660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfc0ff3f3cf0f033c33f3cf00fc3f3000c3c3003c3ff0
noncomputable def c2660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff3cf8cfe3ff8fcd0f083f1fff00f13334c3e
noncomputable def c2660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2660tl c2660tr
noncomputable def c2660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2660t⟩
theorem c2660tl_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tl.values = true := by
  decide +kernel
theorem c2660tr_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tr.values = true := by
  decide +kernel
theorem c2660t_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2660tl c2660tr (by decide +kernel) c2660tl_closed c2660tr_closed
noncomputable def c2660 : VerifiedNonhalting4 := ⟨c2660M,
  GhostNGram.check_neverHalts c2660M c2660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2660t_closed)⟩
noncomputable def c2661M : Machine 4 := unpackMachine4 16675895557
noncomputable def c2661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff033cfcf3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c2661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f8ffe03fcc3e3334fcd0f08f3e
noncomputable def c2661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2661tl c2661tr
noncomputable def c2661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2661t⟩
theorem c2661tl_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661tl.values = true := by
  decide +kernel
theorem c2661tr_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661tr.values = true := by
  decide +kernel
theorem c2661t_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2661tl c2661tr (by decide +kernel) c2661tl_closed c2661tr_closed
noncomputable def c2661 : VerifiedNonhalting4 := ⟨c2661M,
  GhostNGram.check_neverHalts c2661M c2661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2661t_closed)⟩
noncomputable def c2662M : Machine 4 := unpackMachine4 16803903217
noncomputable def c2662tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x19e0001a38000006530200018f54c08dc7800030233e0002b726cf8000adc9871e0000c080678003c357c2400014340000f1ea997c100000a04000000018033da0000601e6400002810000000ca040030078f3d
noncomputable def c2662tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2cfb000a7ef33e0000e58ccfb000a7ef000c000de5de6e00007977c380001e5c0030f1e7d7e3cc000100df67815bb42019e01e21e9f67800082a33e0001788acf80005e22019e056ed0acf80000403
noncomputable def c2662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3913520537122) c2662tl c2662tr
noncomputable def c2662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf1e00f000280018000), (unpackWindows 13 3 5 0x3e1c79b967d8cfb59f033e10e3cdc7becf019fc7980030000), c2662t⟩
theorem c2662tl_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662tl.values = true := by
  decide +kernel
theorem c2662tr_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662tr.values = true := by
  decide +kernel
theorem c2662t_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3913520537122) c2662tl c2662tr (by decide +kernel) c2662tl_closed c2662tr_closed
noncomputable def c2662 : VerifiedNonhalting4 := ⟨c2662M,
  GhostNGram.check_neverHalts c2662M c2662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2662t_closed)⟩
noncomputable def c2663M : Machine 4 := unpackMachine4 16867903217
noncomputable def c2663tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7c1a0000c08000006530241900000c08cf80078dc9b3e001e3725a6400003027c24000f0b40000f1ca99019e000f0b6125800018000000000600cf580001800000000ca040030078e3d
noncomputable def c2663tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x33ec01e1fbecfb00787ef000c3c71f5ecf8000068f000c000de5ccf80003963320c000100df678003862019e01e21c80678f1bb42019e0001639f09000058e7d9e3c6ed0a0d30000403
noncomputable def c2663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 104420098) c2663tl c2663tr
noncomputable def c2663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e3801e00018000), (unpackWindows 14 3 5 0x2cfb19f67c2567c0cf83ecf019ef835a6420c8834c64180030000), c2663t⟩
theorem c2663tl_closed : every (GhostNGram.checkLocal c2663M c2663S 2) c2663tl.values = true := by
  decide +kernel
theorem c2663tr_closed : every (GhostNGram.checkLocal c2663M c2663S 2) c2663tr.values = true := by
  decide +kernel
theorem c2663t_closed : every (GhostNGram.checkLocal c2663M c2663S 2) c2663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 104420098) c2663tl c2663tr (by decide +kernel) c2663tl_closed c2663tr_closed
noncomputable def c2663 : VerifiedNonhalting4 := ⟨c2663M,
  GhostNGram.check_neverHalts c2663M c2663S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2663t_closed)⟩
noncomputable def c2664M : Machine 4 := unpackMachine4 16931903217
noncomputable def c2664tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5b15302000c01db0f6126800030200000194c080000ed8a9900000000600cf580001800000000ca040678003b2d
noncomputable def c2664tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xcf8000395b7c240001a3c0030003797000c3b61f5cc840000403019e01da18a4d300004036990000100d0840000403
noncomputable def c2664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27783071118) c2664tl c2664tr
noncomputable def c2664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1db001d80018000), (unpackWindows 10 3 5 0x1f0919f0019f09350841908699126980030000), c2664t⟩
theorem c2664tl_closed : every (GhostNGram.checkLocal c2664M c2664S 2) c2664tl.values = true := by
  decide +kernel
theorem c2664tr_closed : every (GhostNGram.checkLocal c2664M c2664S 2) c2664tr.values = true := by
  decide +kernel
theorem c2664t_closed : every (GhostNGram.checkLocal c2664M c2664S 2) c2664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27783071118) c2664tl c2664tr (by decide +kernel) c2664tl_closed c2664tr_closed
noncomputable def c2664 : VerifiedNonhalting4 := ⟨c2664M,
  GhostNGram.check_neverHalts c2664M c2664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2664t_closed)⟩
noncomputable def c2665M : Machine 4 := unpackMachine4 17187903217
noncomputable def c2665tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff03c3c0fcf03cfc0f330000c0f0303f0c0ff30
noncomputable def c2665tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c020cf343fcd0c00830cd003c4030d03c343ccd
noncomputable def c2665tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c2665tll c2665tlr
noncomputable def c2665trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc030ccf83f3e3000c303e0fc0800c200f083c3e
noncomputable def c2665trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff000fc0c3f003fcc3c333c0cc0c33330ccfc3
noncomputable def c2665tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49923) c2665trl c2665trr
noncomputable def c2665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c2665tl c2665tr
noncomputable def c2665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2665t⟩
theorem c2665tll_closed : every (GhostNGram.checkLocal c2665M c2665S 2) c2665tll.values = true := by
  decide +kernel
theorem c2665tlr_closed : every (GhostNGram.checkLocal c2665M c2665S 2) c2665tlr.values = true := by
  decide +kernel
theorem c2665tl_closed : every (GhostNGram.checkLocal c2665M c2665S 2) c2665tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c2665tll c2665tlr (by decide +kernel) c2665tll_closed c2665tlr_closed
theorem c2665trl_closed : every (GhostNGram.checkLocal c2665M c2665S 2) c2665trl.values = true := by
  decide +kernel
theorem c2665trr_closed : every (GhostNGram.checkLocal c2665M c2665S 2) c2665trr.values = true := by
  decide +kernel
theorem c2665tr_closed : every (GhostNGram.checkLocal c2665M c2665S 2) c2665tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49923) c2665trl c2665trr (by decide +kernel) c2665trl_closed c2665trr_closed
theorem c2665t_closed : every (GhostNGram.checkLocal c2665M c2665S 2) c2665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c2665tl c2665tr (by decide +kernel) c2665tl_closed c2665tr_closed
noncomputable def c2665 : VerifiedNonhalting4 := ⟨c2665M,
  GhostNGram.check_neverHalts c2665M c2665S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2665t_closed)⟩
noncomputable def c2666M : Machine 4 := unpackMachine4 17251903217
noncomputable def c2666tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c4fcf03cfc0fff03ccc0ff30000c0f0303f0c0f0f0
noncomputable def c2666tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0830020f00833020f33433cd00c340f0d0c3343fcd
noncomputable def c2666tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2666tll c2666tlr
noncomputable def c2666trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c0c30033300c3c030ccf83f3e00f08303e0f0f8c003
noncomputable def c2666trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc003f030fc00ff3330cc3c333c0c3f033030ccfc3
noncomputable def c2666tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13059) c2666trl c2666trr
noncomputable def c2666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c2666tl c2666tr
noncomputable def c2666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2666t⟩
theorem c2666tll_closed : every (GhostNGram.checkLocal c2666M c2666S 2) c2666tll.values = true := by
  decide +kernel
theorem c2666tlr_closed : every (GhostNGram.checkLocal c2666M c2666S 2) c2666tlr.values = true := by
  decide +kernel
theorem c2666tl_closed : every (GhostNGram.checkLocal c2666M c2666S 2) c2666tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2666tll c2666tlr (by decide +kernel) c2666tll_closed c2666tlr_closed
theorem c2666trl_closed : every (GhostNGram.checkLocal c2666M c2666S 2) c2666trl.values = true := by
  decide +kernel
theorem c2666trr_closed : every (GhostNGram.checkLocal c2666M c2666S 2) c2666trr.values = true := by
  decide +kernel
theorem c2666tr_closed : every (GhostNGram.checkLocal c2666M c2666S 2) c2666tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13059) c2666trl c2666trr (by decide +kernel) c2666trl_closed c2666trr_closed
theorem c2666t_closed : every (GhostNGram.checkLocal c2666M c2666S 2) c2666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c2666tl c2666tr (by decide +kernel) c2666tl_closed c2666tr_closed
noncomputable def c2666 : VerifiedNonhalting4 := ⟨c2666M,
  GhostNGram.check_neverHalts c2666M c2666S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2666t_closed)⟩
noncomputable def c2667M : Machine 4 := unpackMachine4 17571903217
noncomputable def c2667tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5b15302000c01db0f6136800030200000194c080000ed8a9900000000600cf580001800000000ca040678003b2d
noncomputable def c2667tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xcf800039db7c260001a3c0030003797000c3b61f5cc948000483019e01da18a6d300004836992000120d2948000483
noncomputable def c2667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27783071118) c2667tl c2667tr
noncomputable def c2667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1db001d80018000), (unpackWindows 10 3 5 0x1f0999f0019f09b52949929699336980030000), c2667t⟩
theorem c2667tl_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667tl.values = true := by
  decide +kernel
theorem c2667tr_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667tr.values = true := by
  decide +kernel
theorem c2667t_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27783071118) c2667tl c2667tr (by decide +kernel) c2667tl_closed c2667tr_closed
noncomputable def c2667 : VerifiedNonhalting4 := ⟨c2667M,
  GhostNGram.check_neverHalts c2667M c2667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2667t_closed)⟩
noncomputable def c2668M : Machine 4 := unpackMachine4 16803911217
noncomputable def c2668tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd003c700f1000340031000c0f0300c3c30031
noncomputable def c2668tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f0200c0b030203c0b000200f3703cd000083002
noncomputable def c2668tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c2668tll c2668tlr
noncomputable def c2668trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033e30f08303e00cf803c20030b00c23030b03c2
noncomputable def c2668trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03ff003f003ff03c33000c00c300f0c003f
noncomputable def c2668tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c2668trl c2668trr
noncomputable def c2668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52994) c2668tl c2668tr
noncomputable def c2668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c2668t⟩
theorem c2668tll_closed : every (GhostNGram.checkLocal c2668M c2668S 2) c2668tll.values = true := by
  decide +kernel
theorem c2668tlr_closed : every (GhostNGram.checkLocal c2668M c2668S 2) c2668tlr.values = true := by
  decide +kernel
theorem c2668tl_closed : every (GhostNGram.checkLocal c2668M c2668S 2) c2668tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c2668tll c2668tlr (by decide +kernel) c2668tll_closed c2668tlr_closed
theorem c2668trl_closed : every (GhostNGram.checkLocal c2668M c2668S 2) c2668trl.values = true := by
  decide +kernel
theorem c2668trr_closed : every (GhostNGram.checkLocal c2668M c2668S 2) c2668trr.values = true := by
  decide +kernel
theorem c2668tr_closed : every (GhostNGram.checkLocal c2668M c2668S 2) c2668tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c2668trl c2668trr (by decide +kernel) c2668trl_closed c2668trr_closed
theorem c2668t_closed : every (GhostNGram.checkLocal c2668M c2668S 2) c2668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52994) c2668tl c2668tr (by decide +kernel) c2668tl_closed c2668tr_closed
noncomputable def c2668 : VerifiedNonhalting4 := ⟨c2668M,
  GhostNGram.check_neverHalts c2668M c2668S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2668t_closed)⟩
noncomputable def c2669M : Machine 4 := unpackMachine4 16931911217
noncomputable def c2669t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c00ff00f08303e00cf830cd00f3430f0000c0f030003c40f02
noncomputable def c2669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2669t⟩
theorem c2669t_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669t.values = true := by
  decide +kernel
noncomputable def c2669 : VerifiedNonhalting4 := ⟨c2669M,
  GhostNGram.check_neverHalts c2669M c2669S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2669t_closed)⟩
noncomputable def c2670M : Machine 4 := unpackMachine4 17059911217
noncomputable def c2670tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c430cd0ffc0fff0003c43cf00cfc00f30000c0f0300c3c0f3f0
noncomputable def c2670tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc0cff0fcf803c303f0c303e00cf80f0203f343fcd00f080f3e
noncomputable def c2670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c2670tl c2670tr
noncomputable def c2670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2670t⟩
theorem c2670tl_closed : every (GhostNGram.checkLocal c2670M c2670S 2) c2670tl.values = true := by
  decide +kernel
theorem c2670tr_closed : every (GhostNGram.checkLocal c2670M c2670S 2) c2670tr.values = true := by
  decide +kernel
theorem c2670t_closed : every (GhostNGram.checkLocal c2670M c2670S 2) c2670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c2670tl c2670tr (by decide +kernel) c2670tl_closed c2670tr_closed
noncomputable def c2670 : VerifiedNonhalting4 := ⟨c2670M,
  GhostNGram.check_neverHalts c2670M c2670S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2670t_closed)⟩
noncomputable def c2671M : Machine 4 := unpackMachine4 17187911217
noncomputable def c2671t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c00ff00f08303e00cf830cd00f3430f0000c0f030003c40f02
noncomputable def c2671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2671t⟩
theorem c2671t_closed : every (GhostNGram.checkLocal c2671M c2671S 2) c2671t.values = true := by
  decide +kernel
noncomputable def c2671 : VerifiedNonhalting4 := ⟨c2671M,
  GhostNGram.check_neverHalts c2671M c2671S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2671t_closed)⟩
noncomputable def c2672M : Machine 4 := unpackMachine4 17251911217
noncomputable def c2672tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcd0f33403cd003c43ff03ffc030cd0cfc030f00f3c0fc30000c0f0303fcc0f3f0
noncomputable def c2672tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc0cff00f0c0c0303c0c0fc30fcf8033e03cf8303e03c0803c20f0f80003
noncomputable def c2672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c2672tl c2672tr
noncomputable def c2672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c2672t⟩
theorem c2672tl_closed : every (GhostNGram.checkLocal c2672M c2672S 2) c2672tl.values = true := by
  decide +kernel
theorem c2672tr_closed : every (GhostNGram.checkLocal c2672M c2672S 2) c2672tr.values = true := by
  decide +kernel
theorem c2672t_closed : every (GhostNGram.checkLocal c2672M c2672S 2) c2672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c2672tl c2672tr (by decide +kernel) c2672tl_closed c2672tr_closed
noncomputable def c2672 : VerifiedNonhalting4 := ⟨c2672M,
  GhostNGram.check_neverHalts c2672M c2672S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2672t_closed)⟩
noncomputable def c2673M : Machine 4 := unpackMachine4 17443911217
noncomputable def c2673t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc00ff00f08303e00cf830cd00f3430f0000c0f030003c40f02
noncomputable def c2673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2673t⟩
theorem c2673t_closed : every (GhostNGram.checkLocal c2673M c2673S 2) c2673t.values = true := by
  decide +kernel
noncomputable def c2673 : VerifiedNonhalting4 := ⟨c2673M,
  GhostNGram.check_neverHalts c2673M c2673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2673t_closed)⟩
noncomputable def c2674M : Machine 4 := unpackMachine4 17891911217
noncomputable def c2674t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3003fc033e00f08303e00fcc30cd00f3430f0000c0f030003c40f02
noncomputable def c2674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2674t⟩
theorem c2674t_closed : every (GhostNGram.checkLocal c2674M c2674S 2) c2674t.values = true := by
  decide +kernel
noncomputable def c2674 : VerifiedNonhalting4 := ⟨c2674M,
  GhostNGram.check_neverHalts c2674M c2674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2674t_closed)⟩
noncomputable def c2675M : Machine 4 := unpackMachine4 16739919217
noncomputable def c2675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08c02330b0f100c3c3003c4ccd
noncomputable def c2675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff33f03ff03f3f08c3ec00c33f
noncomputable def c2675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2675tl c2675tr
noncomputable def c2675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2675t⟩
theorem c2675tl_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675tl.values = true := by
  decide +kernel
theorem c2675tr_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675tr.values = true := by
  decide +kernel
theorem c2675t_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2675tl c2675tr (by decide +kernel) c2675tl_closed c2675tr_closed
noncomputable def c2675 : VerifiedNonhalting4 := ⟨c2675M,
  GhostNGram.check_neverHalts c2675M c2675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2675t_closed)⟩
noncomputable def c2676M : Machine 4 := unpackMachine4 16803919217
noncomputable def c2676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3308c02030b0c203c70f100c3c3000c4ccd
noncomputable def c2676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc33fccfc0ffc00c03fcf08fc230fb03f
noncomputable def c2676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2676tl c2676tr
noncomputable def c2676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2676t⟩
theorem c2676tl_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676tl.values = true := by
  decide +kernel
theorem c2676tr_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676tr.values = true := by
  decide +kernel
theorem c2676t_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2676tl c2676tr (by decide +kernel) c2676tl_closed c2676tr_closed
noncomputable def c2676 : VerifiedNonhalting4 := ⟨c2676M,
  GhostNGram.check_neverHalts c2676M c2676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2676t_closed)⟩
noncomputable def c2677M : Machine 4 := unpackMachine4 16867919217
noncomputable def c2677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c20008c02330b0f100c3c3003c4ccd
noncomputable def c2677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff0cff33f03ff0033f08c3e000f03f
noncomputable def c2677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2677tl c2677tr
noncomputable def c2677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2677t⟩
theorem c2677tl_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677tl.values = true := by
  decide +kernel
theorem c2677tr_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677tr.values = true := by
  decide +kernel
theorem c2677t_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2677tl c2677tr (by decide +kernel) c2677tl_closed c2677tr_closed
noncomputable def c2677 : VerifiedNonhalting4 := ⟨c2677M,
  GhostNGram.check_neverHalts c2677M c2677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2677t_closed)⟩
noncomputable def c2678M : Machine 4 := unpackMachine4 16931919217
noncomputable def c2678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c23008cc20f0b0f100c3c3003c4ccd
noncomputable def c2678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff33f03ff03f30f8003c00c33f
noncomputable def c2678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2678tl c2678tr
noncomputable def c2678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2678t⟩
theorem c2678tl_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tl.values = true := by
  decide +kernel
theorem c2678tr_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tr.values = true := by
  decide +kernel
theorem c2678t_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2678tl c2678tr (by decide +kernel) c2678tl_closed c2678tr_closed
noncomputable def c2678 : VerifiedNonhalting4 := ⟨c2678M,
  GhostNGram.check_neverHalts c2678M c2678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2678t_closed)⟩
noncomputable def c2679M : Machine 4 := unpackMachine4 17187919217
noncomputable def c2679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08c02330b0f100c3c3003c4ccd
noncomputable def c2679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff33f03ff03f3f08c3ec00c33f
noncomputable def c2679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2679tl c2679tr
noncomputable def c2679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2679t⟩
theorem c2679tl_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679tl.values = true := by
  decide +kernel
theorem c2679tr_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679tr.values = true := by
  decide +kernel
theorem c2679t_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2679tl c2679tr (by decide +kernel) c2679tl_closed c2679tr_closed
noncomputable def c2679 : VerifiedNonhalting4 := ⟨c2679M,
  GhostNGram.check_neverHalts c2679M c2679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2679t_closed)⟩
noncomputable def c2680M : Machine 4 := unpackMachine4 17251919217
noncomputable def c2680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c23008cc20f0b0f100c3c3003c4ccd
noncomputable def c2680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff0cff33f03fc03f30fb003300f03f
noncomputable def c2680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2680tl c2680tr
noncomputable def c2680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2680t⟩
theorem c2680tl_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680tl.values = true := by
  decide +kernel
theorem c2680tr_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680tr.values = true := by
  decide +kernel
theorem c2680t_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2680tl c2680tr (by decide +kernel) c2680tl_closed c2680tr_closed
noncomputable def c2680 : VerifiedNonhalting4 := ⟨c2680M,
  GhostNGram.check_neverHalts c2680M c2680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2680t_closed)⟩
noncomputable def c2681M : Machine 4 := unpackMachine4 17379919217
noncomputable def c2681tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc30803c2cc00833cdccf3430c20c33400f130334f030000c330303c3c330cd
noncomputable def c2681tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff303fc0f3f00cfcc33f33cfc3333ccccf303eccf08303e300ccc03f
noncomputable def c2681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c2681tl c2681tr
noncomputable def c2681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c2681t⟩
theorem c2681tl_closed : every (GhostNGram.checkLocal c2681M c2681S 2) c2681tl.values = true := by
  decide +kernel
theorem c2681tr_closed : every (GhostNGram.checkLocal c2681M c2681S 2) c2681tr.values = true := by
  decide +kernel
theorem c2681t_closed : every (GhostNGram.checkLocal c2681M c2681S 2) c2681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c2681tl c2681tr (by decide +kernel) c2681tl_closed c2681tr_closed
noncomputable def c2681 : VerifiedNonhalting4 := ⟨c2681M,
  GhostNGram.check_neverHalts c2681M c2681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2681t_closed)⟩
noncomputable def c2682M : Machine 4 := unpackMachine4 17507919217
noncomputable def c2682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08c02330b0f100c3c3003c4ccd
noncomputable def c2682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff33f03ff03f3f08c3ec0cc33f
noncomputable def c2682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2682tl c2682tr
noncomputable def c2682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2682t⟩
theorem c2682tl_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tl.values = true := by
  decide +kernel
theorem c2682tr_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tr.values = true := by
  decide +kernel
theorem c2682t_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2682tl c2682tr (by decide +kernel) c2682tl_closed c2682tr_closed
noncomputable def c2682 : VerifiedNonhalting4 := ⟨c2682M,
  GhostNGram.check_neverHalts c2682M c2682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2682t_closed)⟩
noncomputable def c2683M : Machine 4 := unpackMachine4 17571919217
noncomputable def c2683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf08fc2330bcc20f08ccdf3340f100c3c30c3c4c02
noncomputable def c2683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff33f3cfff3ff0cf03f30fb03330cc33f
noncomputable def c2683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2683tl c2683tr
noncomputable def c2683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2683t⟩
theorem c2683tl_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683tl.values = true := by
  decide +kernel
theorem c2683tr_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683tr.values = true := by
  decide +kernel
theorem c2683t_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2683tl c2683tr (by decide +kernel) c2683tl_closed c2683tr_closed
noncomputable def c2683 : VerifiedNonhalting4 := ⟨c2683M,
  GhostNGram.check_neverHalts c2683M c2683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2683t_closed)⟩
noncomputable def c2684M : Machine 4 := unpackMachine4 17827919217
noncomputable def c2684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08c02330b0f100c3c3003c4ccd
noncomputable def c2684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff33f03ff03f3f08c3ec0cc33f
noncomputable def c2684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2684tl c2684tr
noncomputable def c2684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2684t⟩
theorem c2684tl_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684tl.values = true := by
  decide +kernel
theorem c2684tr_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684tr.values = true := by
  decide +kernel
theorem c2684t_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2684tl c2684tr (by decide +kernel) c2684tl_closed c2684tr_closed
noncomputable def c2684 : VerifiedNonhalting4 := ⟨c2684M,
  GhostNGram.check_neverHalts c2684M c2684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2684t_closed)⟩
noncomputable def c2685M : Machine 4 := unpackMachine4 16675935237
noncomputable def c2685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c4cfd03c70f133c7c0c3333c3000c3030c033ccc
noncomputable def c2685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff3fe3ffbffeff08c3e0f0b3c23f083fe
noncomputable def c2685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2685tl c2685tr
noncomputable def c2685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2685t⟩
theorem c2685tl_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685tl.values = true := by
  decide +kernel
theorem c2685tr_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685tr.values = true := by
  decide +kernel
theorem c2685t_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2685tl c2685tr (by decide +kernel) c2685tl_closed c2685tr_closed
noncomputable def c2685 : VerifiedNonhalting4 := ⟨c2685M,
  GhostNGram.check_neverHalts c2685M c2685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2685t_closed)⟩
noncomputable def c2686M : Machine 4 := unpackMachine4 16675935337
noncomputable def c2686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfd0f08c3e3033c0c00c3c3000300f1
noncomputable def c2686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2686t⟩
theorem c2686t_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686t.values = true := by
  decide +kernel
noncomputable def c2686 : VerifiedNonhalting4 := ⟨c2686M,
  GhostNGram.check_neverHalts c2686M c2686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2686t_closed)⟩
noncomputable def c2687M : Machine 4 := unpackMachine4 16675935357
noncomputable def c2687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33f43c230f80f100c3c30f030c3d
noncomputable def c2687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2687t⟩
theorem c2687t_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687t.values = true := by
  decide +kernel
noncomputable def c2687 : VerifiedNonhalting4 := ⟨c2687M,
  GhostNGram.check_neverHalts c2687M c2687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2687t_closed)⟩
noncomputable def c2688M : Machine 4 := unpackMachine4 16675935377
noncomputable def c2688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c230f80f100c3c30f030cfd
noncomputable def c2688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2688t⟩
theorem c2688t_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688t.values = true := by
  decide +kernel
noncomputable def c2688 : VerifiedNonhalting4 := ⟨c2688M,
  GhostNGram.check_neverHalts c2688M c2688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2688t_closed)⟩
noncomputable def c2689M : Machine 4 := unpackMachine4 16675935437
noncomputable def c2689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3f43c230f80f100c3c30f0f0cfd
noncomputable def c2689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2689t⟩
theorem c2689t_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689t.values = true := by
  decide +kernel
noncomputable def c2689 : VerifiedNonhalting4 := ⟨c2689M,
  GhostNGram.check_neverHalts c2689M c2689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2689t_closed)⟩
noncomputable def c2690M : Machine 4 := unpackMachine4 16675935457
noncomputable def c2690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f80ff0f08c3e33f80f133f7c3c00c3c30f0c7cfd
noncomputable def c2690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2690t⟩
theorem c2690t_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690t.values = true := by
  decide +kernel
noncomputable def c2690 : VerifiedNonhalting4 := ⟨c2690M,
  GhostNGram.check_neverHalts c2690M c2690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2690t_closed)⟩
noncomputable def c2691M : Machine 4 := unpackMachine4 16675935537
noncomputable def c2691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe03fcc3e0fc4cfd0f08cfe
noncomputable def c2691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2691tl c2691tr
noncomputable def c2691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2691t⟩
theorem c2691tl_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691tl.values = true := by
  decide +kernel
theorem c2691tr_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691tr.values = true := by
  decide +kernel
theorem c2691t_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2691tl c2691tr (by decide +kernel) c2691tl_closed c2691tr_closed
noncomputable def c2691 : VerifiedNonhalting4 := ⟨c2691M,
  GhostNGram.check_neverHalts c2691M c2691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2691t_closed)⟩
noncomputable def c2692M : Machine 4 := unpackMachine4 16675935557
noncomputable def c2692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c230f80f100c3c30f0f0cfd
noncomputable def c2692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2692t⟩
theorem c2692t_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692t.values = true := by
  decide +kernel
noncomputable def c2692 : VerifiedNonhalting4 := ⟨c2692M,
  GhostNGram.check_neverHalts c2692M c2692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2692t_closed)⟩
noncomputable def c2693M : Machine 4 := unpackMachine4 16675935577
noncomputable def c2693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f08c3e33f80f100c3c30f0f0cfd
noncomputable def c2693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2693t⟩
theorem c2693t_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693t.values = true := by
  decide +kernel
noncomputable def c2693 : VerifiedNonhalting4 := ⟨c2693M,
  GhostNGram.check_neverHalts c2693M c2693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2693t_closed)⟩
noncomputable def c2694M : Machine 4 := unpackMachine4 16675935597
noncomputable def c2694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30fbc3e03fccfdf3f7c3c00c3c3003c43c2
noncomputable def c2694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2694t⟩
theorem c2694t_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694t.values = true := by
  decide +kernel
noncomputable def c2694 : VerifiedNonhalting4 := ⟨c2694M,
  GhostNGram.check_neverHalts c2694M c2694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2694t_closed)⟩
noncomputable def c2695M : Machine 4 := unpackMachine4 16675943237
noncomputable def c2695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4cfd33c40f1c3c7cf1f333c0c3333c3000c3030c033c31
noncomputable def c2695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcffe0ffb3fefff8c3e33f8fc20f0b3c2ff0bcfe
noncomputable def c2695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2695tl c2695tr
noncomputable def c2695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2695t⟩
theorem c2695tl_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695tl.values = true := by
  decide +kernel
theorem c2695tr_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695tr.values = true := by
  decide +kernel
theorem c2695t_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2695tl c2695tr (by decide +kernel) c2695tl_closed c2695tr_closed
noncomputable def c2695 : VerifiedNonhalting4 := ⟨c2695M,
  GhostNGram.check_neverHalts c2695M c2695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2695t_closed)⟩
noncomputable def c2696M : Machine 4 := unpackMachine4 16675943337
noncomputable def c2696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33fbcfe0f08cfdf3f4c3e03c7c0cf0c400c00c3c303033c3d
noncomputable def c2696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2696t⟩
theorem c2696t_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696t.values = true := by
  decide +kernel
noncomputable def c2696 : VerifiedNonhalting4 := ⟨c2696M,
  GhostNGram.check_neverHalts c2696M c2696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2696t_closed)⟩
noncomputable def c2697M : Machine 4 := unpackMachine4 16675943357
noncomputable def c2697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f80ff30fbcfd0f08cfef0f40f130f7c0c00c3c30f0c4cfd
noncomputable def c2697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2697t⟩
theorem c2697t_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697t.values = true := by
  decide +kernel
noncomputable def c2697 : VerifiedNonhalting4 := ⟨c2697M,
  GhostNGram.check_neverHalts c2697M c2697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2697t_closed)⟩
noncomputable def c2698M : Machine 4 := unpackMachine4 16675943377
noncomputable def c2698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f80fff0f83c230f8cfe33f40f1f0f7c0c00c3c30f0c7cfd
noncomputable def c2698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2698t⟩
theorem c2698t_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698t.values = true := by
  decide +kernel
noncomputable def c2698 : VerifiedNonhalting4 := ⟨c2698M,
  GhostNGram.check_neverHalts c2698M c2698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2698t_closed)⟩
noncomputable def c2699M : Machine 4 := unpackMachine4 16675943437
noncomputable def c2699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe03fcc3ef3f43c233f80f1f0f7c3c00c3c30f0c4cfd
noncomputable def c2699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2699t⟩
theorem c2699t_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699t.values = true := by
  decide +kernel
noncomputable def c2699 : VerifiedNonhalting4 := ⟨c2699M,
  GhostNGram.check_neverHalts c2699M c2699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2699t_closed)⟩
noncomputable def c2700M : Machine 4 := unpackMachine4 16675943457
noncomputable def c2700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe03fcc3ef3f43c233f80f1f0f7c3c00c3c30f0c4cfd
noncomputable def c2700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2700t⟩
theorem c2700t_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700t.values = true := by
  decide +kernel
noncomputable def c2700 : VerifiedNonhalting4 := ⟨c2700M,
  GhostNGram.check_neverHalts c2700M c2700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2700t_closed)⟩
noncomputable def c2701M : Machine 4 := unpackMachine4 16675943537
noncomputable def c2701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c2701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcfe3ff80ff0f08c3ef0f4cfdf3f4cfe
noncomputable def c2701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2701tl c2701tr
noncomputable def c2701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2701t⟩
theorem c2701tl_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701tl.values = true := by
  decide +kernel
theorem c2701tr_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701tr.values = true := by
  decide +kernel
theorem c2701t_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2701tl c2701tr (by decide +kernel) c2701tl_closed c2701tr_closed
noncomputable def c2701 : VerifiedNonhalting4 := ⟨c2701M,
  GhostNGram.check_neverHalts c2701M c2701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2701t_closed)⟩
noncomputable def c2702M : Machine 4 := unpackMachine4 16675943557
noncomputable def c2702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe03fcc3ef3f43c233f80f1f0f7c3c00c3c30f0c4cfd
noncomputable def c2702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2702t⟩
theorem c2702t_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702t.values = true := by
  decide +kernel
noncomputable def c2702 : VerifiedNonhalting4 := ⟨c2702M,
  GhostNGram.check_neverHalts c2702M c2702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2702t_closed)⟩
noncomputable def c2703M : Machine 4 := unpackMachine4 16675943577
noncomputable def c2703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe03fcc3ef3f43c233f80f1f0f7c3c00c3c30f0c4cfd
noncomputable def c2703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2703t⟩
theorem c2703t_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703t.values = true := by
  decide +kernel
noncomputable def c2703 : VerifiedNonhalting4 := ⟨c2703M,
  GhostNGram.check_neverHalts c2703M c2703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2703t_closed)⟩
noncomputable def c2704M : Machine 4 := unpackMachine4 16675943597
noncomputable def c2704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fccfe30fbc3ef3fbcfdf0f4cfdf0c4030f0c3c3c03c43c2
noncomputable def c2704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2704t⟩
theorem c2704t_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704t.values = true := by
  decide +kernel
noncomputable def c2704 : VerifiedNonhalting4 := ⟨c2704M,
  GhostNGram.check_neverHalts c2704M c2704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2704t_closed)⟩
noncomputable def c2705M : Machine 4 := unpackMachine4 16675951217
noncomputable def c2705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f08c3ef0f8cfd00c3c3003c7cfd
noncomputable def c2705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2705t⟩
theorem c2705t_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705t.values = true := by
  decide +kernel
noncomputable def c2705 : VerifiedNonhalting4 := ⟨c2705M,
  GhostNGram.check_neverHalts c2705M c2705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2705t_closed)⟩
noncomputable def c2706M : Machine 4 := unpackMachine4 16739959217
noncomputable def c2706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffc3f03fcc3e3f0bfc2c00c3c2f3f7c02c3c4030f0c00f133f73c2
noncomputable def c2706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2706t⟩
theorem c2706t_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706t.values = true := by
  decide +kernel
noncomputable def c2706 : VerifiedNonhalting4 := ⟨c2706M,
  GhostNGram.check_neverHalts c2706M c2706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2706t_closed)⟩
noncomputable def c2707M : Machine 4 := unpackMachine4 16803959217
noncomputable def c2707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30bcfd300bc0203c70f100c3c3000c4cfd
noncomputable def c2707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03ff0fc0ffff08c3e0f0b3c23f0b003
noncomputable def c2707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2707tl c2707tr
noncomputable def c2707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2707t⟩
theorem c2707tl_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707tl.values = true := by
  decide +kernel
theorem c2707tr_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707tr.values = true := by
  decide +kernel
theorem c2707t_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2707tl c2707tr (by decide +kernel) c2707tl_closed c2707tr_closed
noncomputable def c2707 : VerifiedNonhalting4 := ⟨c2707M,
  GhostNGram.check_neverHalts c2707M c2707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2707t_closed)⟩
noncomputable def c2708M : Machine 4 := unpackMachine4 16867959217
noncomputable def c2708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2f3f4002f00b0f100c3c3003c4cfd
noncomputable def c2708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc3f03fc0033f0bfc230fb003
noncomputable def c2708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2708tl c2708tr
noncomputable def c2708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2708t⟩
theorem c2708tl_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tl.values = true := by
  decide +kernel
theorem c2708tr_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tr.values = true := by
  decide +kernel
theorem c2708t_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2708tl c2708tr (by decide +kernel) c2708tl_closed c2708tr_closed
noncomputable def c2708 : VerifiedNonhalting4 := ⟨c2708M,
  GhostNGram.check_neverHalts c2708M c2708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2708t_closed)⟩
noncomputable def c2709M : Machine 4 := unpackMachine4 16931959217
noncomputable def c2709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0bcfdf00b0f100c3c3003c4cfd
noncomputable def c2709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc3f03fc0033f0bfc230fb003
noncomputable def c2709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2709tl c2709tr
noncomputable def c2709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2709t⟩
theorem c2709tl_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709tl.values = true := by
  decide +kernel
theorem c2709tr_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709tr.values = true := by
  decide +kernel
theorem c2709t_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2709tl c2709tr (by decide +kernel) c2709tl_closed c2709tr_closed
noncomputable def c2709 : VerifiedNonhalting4 := ⟨c2709M,
  GhostNGram.check_neverHalts c2709M c2709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2709t_closed)⟩
noncomputable def c2710M : Machine 4 := unpackMachine4 17059959217
noncomputable def c2710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fc0ffc00c3c230f8c3ff3f40fd33f7c3000c0c3003c7c02
noncomputable def c2710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2710t⟩
theorem c2710t_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710t.values = true := by
  decide +kernel
noncomputable def c2710 : VerifiedNonhalting4 := ⟨c2710M,
  GhostNGram.check_neverHalts c2710M c2710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2710t_closed)⟩
noncomputable def c2711M : Machine 4 := unpackMachine4 17187959217
noncomputable def c2711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fc0ff0f08c3ec00fcfd30080f100c3c3033f7c02
noncomputable def c2711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2711t⟩
theorem c2711t_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711t.values = true := by
  decide +kernel
noncomputable def c2711 : VerifiedNonhalting4 := ⟨c2711M,
  GhostNGram.check_neverHalts c2711M c2711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2711t_closed)⟩
noncomputable def c2712M : Machine 4 := unpackMachine4 17251959217
noncomputable def c2712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3ff0ffc03c00cc0300fc3c2300bc0233f4030f0c00f1f3f4c3e
noncomputable def c2712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2712t⟩
theorem c2712t_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712t.values = true := by
  decide +kernel
noncomputable def c2712 : VerifiedNonhalting4 := ⟨c2712M,
  GhostNGram.check_neverHalts c2712M c2712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2712t_closed)⟩
noncomputable def c2713M : Machine 4 := unpackMachine4 17379959217
noncomputable def c2713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00b0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c2713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30ffc3f03fcc3ecf08fc2ff0b033
noncomputable def c2713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2713tl c2713tr
noncomputable def c2713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2713t⟩
theorem c2713tl_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tl.values = true := by
  decide +kernel
theorem c2713tr_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tr.values = true := by
  decide +kernel
theorem c2713t_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2713tl c2713tr (by decide +kernel) c2713tl_closed c2713tr_closed
noncomputable def c2713 : VerifiedNonhalting4 := ⟨c2713M,
  GhostNGram.check_neverHalts c2713M c2713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2713t_closed)⟩
noncomputable def c2714M : Machine 4 := unpackMachine4 17507959217
noncomputable def c2714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00bcfd300b0f100c3c3003c4cfd
noncomputable def c2714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc3f03fcc3ecf08fc2ff0b033
noncomputable def c2714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2714tl c2714tr
noncomputable def c2714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2714t⟩
theorem c2714tl_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tl.values = true := by
  decide +kernel
theorem c2714tr_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tr.values = true := by
  decide +kernel
theorem c2714t_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2714tl c2714tr (by decide +kernel) c2714tl_closed c2714tr_closed
noncomputable def c2714 : VerifiedNonhalting4 := ⟨c2714M,
  GhostNGram.check_neverHalts c2714M c2714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2714t_closed)⟩
noncomputable def c2715M : Machine 4 := unpackMachine4 17571959217
noncomputable def c2715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2f3f7c020f0b0f100c3c3003c4cfd
noncomputable def c2715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc3f03fcc33ff08c3ec0cfc33
noncomputable def c2715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2715tl c2715tr
noncomputable def c2715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2715t⟩
theorem c2715tl_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715tl.values = true := by
  decide +kernel
theorem c2715tr_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715tr.values = true := by
  decide +kernel
theorem c2715t_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2715tl c2715tr (by decide +kernel) c2715tl_closed c2715tr_closed
noncomputable def c2715 : VerifiedNonhalting4 := ⟨c2715M,
  GhostNGram.check_neverHalts c2715M c2715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2715t_closed)⟩
noncomputable def c2716M : Machine 4 := unpackMachine4 17699959217
noncomputable def c2716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33f7cfd0ff7cf000c3c3033c00f1
noncomputable def c2716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fc0ff33ffc3ef0083c230fb033
noncomputable def c2716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2716tl c2716tr
noncomputable def c2716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2716t⟩
theorem c2716tl_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716tl.values = true := by
  decide +kernel
theorem c2716tr_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716tr.values = true := by
  decide +kernel
theorem c2716t_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2716tl c2716tr (by decide +kernel) c2716tl_closed c2716tr_closed
noncomputable def c2716 : VerifiedNonhalting4 := ⟨c2716M,
  GhostNGram.check_neverHalts c2716M c2716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2716t_closed)⟩
noncomputable def c2717M : Machine 4 := unpackMachine4 17827959217
noncomputable def c2717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf308c02f008cc2c3c4cfd00c3c3003c7cfd
noncomputable def c2717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0ffc3f03fcc3ecf08fc2ff0b033
noncomputable def c2717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2717tl c2717tr
noncomputable def c2717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2717t⟩
theorem c2717tl_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tl.values = true := by
  decide +kernel
theorem c2717tr_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tr.values = true := by
  decide +kernel
theorem c2717t_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2717tl c2717tr (by decide +kernel) c2717tl_closed c2717tr_closed
noncomputable def c2717 : VerifiedNonhalting4 := ⟨c2717M,
  GhostNGram.check_neverHalts c2717M c2717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2717t_closed)⟩
noncomputable def c2718M : Machine 4 := unpackMachine4 16675975237
noncomputable def c2718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfd0f08c3e03303cc00c3c3000300f1
noncomputable def c2718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2718t⟩
theorem c2718t_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718t.values = true := by
  decide +kernel
noncomputable def c2718 : VerifiedNonhalting4 := ⟨c2718M,
  GhostNGram.check_neverHalts c2718M c2718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2718t_closed)⟩
noncomputable def c2719M : Machine 4 := unpackMachine4 16675975257
noncomputable def c2719tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd9b6a65eb8000048d000039b6a6400325b36e033d694b613000300736e00000000ca04cf5800384c33d604a5b00cf5a5296c0000c96df0f0000000018033d600006000030077c3c33d60025b00cf5812d84c
noncomputable def c2719tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xcd9b5f5c0030003797000c39b5f5c06780735b6000136d4c08067800058e019e96cd6d806c252d9dd01b0000e77406c012d9dd7ae004a52d4067812dbad019e94b6eb5eb800094b57ae094a52d40000065302
noncomputable def c2719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27783084973) c2719tl c2719tr
noncomputable def c2719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x96cc039b66d1cda94b4096a529025200240018000), (unpackWindows 4 3 5 0x19e67ac0030000), c2719t⟩
theorem c2719tl_closed : every (GhostNGram.checkLocal c2719M c2719S 2) c2719tl.values = true := by
  decide +kernel
theorem c2719tr_closed : every (GhostNGram.checkLocal c2719M c2719S 2) c2719tr.values = true := by
  decide +kernel
theorem c2719t_closed : every (GhostNGram.checkLocal c2719M c2719S 2) c2719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27783084973) c2719tl c2719tr (by decide +kernel) c2719tl_closed c2719tr_closed
noncomputable def c2719 : VerifiedNonhalting4 := ⟨c2719M,
  GhostNGram.check_neverHalts c2719M c2719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2719t_closed)⟩
noncomputable def c2720M : Machine 4 := unpackMachine4 16675975297
noncomputable def c2720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c230f80f100c3c300f30cfd
noncomputable def c2720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2720t⟩
theorem c2720t_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720t.values = true := by
  decide +kernel
noncomputable def c2720 : VerifiedNonhalting4 := ⟨c2720M,
  GhostNGram.check_neverHalts c2720M c2720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2720t_closed)⟩
noncomputable def c2721M : Machine 4 := unpackMachine4 16675975337
noncomputable def c2721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33ccc3033c0c3c33cf0ffc033000c3c30fcc000c
noncomputable def c2721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcf3e33f8ffe3ff43c2ff300f133f4c3e
noncomputable def c2721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2721tl c2721tr
noncomputable def c2721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2721t⟩
theorem c2721tl_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tl.values = true := by
  decide +kernel
theorem c2721tr_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tr.values = true := by
  decide +kernel
theorem c2721t_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2721tl c2721tr (by decide +kernel) c2721tl_closed c2721tr_closed
noncomputable def c2721 : VerifiedNonhalting4 := ⟨c2721M,
  GhostNGram.check_neverHalts c2721M c2721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2721t_closed)⟩
noncomputable def c2722M : Machine 4 := unpackMachine4 16675975437
noncomputable def c2722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f80fff3f40f133f43c23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c2722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2722t⟩
theorem c2722t_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722t.values = true := by
  decide +kernel
noncomputable def c2722 : VerifiedNonhalting4 := ⟨c2722M,
  GhostNGram.check_neverHalts c2722M c2722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2722t_closed)⟩
noncomputable def c2723M : Machine 4 := unpackMachine4 16675975457
noncomputable def c2723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c230f80f100c3c300ff0cfd
noncomputable def c2723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2723t⟩
theorem c2723t_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723t.values = true := by
  decide +kernel
noncomputable def c2723 : VerifiedNonhalting4 := ⟨c2723M,
  GhostNGram.check_neverHalts c2723M c2723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2723t_closed)⟩
noncomputable def c2724M : Machine 4 := unpackMachine4 16675975497
noncomputable def c2724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0f83c230f80ff33f7ffc03c43fc00c3c303ff3cfd
noncomputable def c2724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2724t⟩
theorem c2724t_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724t.values = true := by
  decide +kernel
noncomputable def c2724 : VerifiedNonhalting4 := ⟨c2724M,
  GhostNGram.check_neverHalts c2724M c2724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2724t_closed)⟩
noncomputable def c2725M : Machine 4 := unpackMachine4 16675975537
noncomputable def c2725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe03fcc3e0fc4cfd0f08cfe
noncomputable def c2725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2725tl c2725tr
noncomputable def c2725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2725t⟩
theorem c2725tl_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tl.values = true := by
  decide +kernel
theorem c2725tr_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tr.values = true := by
  decide +kernel
theorem c2725t_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2725tl c2725tr (by decide +kernel) c2725tl_closed c2725tr_closed
noncomputable def c2725 : VerifiedNonhalting4 := ⟨c2725M,
  GhostNGram.check_neverHalts c2725M c2725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2725t_closed)⟩
noncomputable def c2726M : Machine 4 := unpackMachine4 16675975557
noncomputable def c2726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcffe03fcc3e3ff43c233f83f1fff00f1f3f0030f0c3c3c0ff0cfd
noncomputable def c2726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2726t⟩
theorem c2726t_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726t.values = true := by
  decide +kernel
noncomputable def c2726 : VerifiedNonhalting4 := ⟨c2726M,
  GhostNGram.check_neverHalts c2726M c2726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2726t_closed)⟩
noncomputable def c2727M : Machine 4 := unpackMachine4 16675975577
noncomputable def c2727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff33f83c230f8ffe03c43fcfff3c3c00c3c30f3f0cfd
noncomputable def c2727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2727t⟩
theorem c2727t_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727t.values = true := by
  decide +kernel
noncomputable def c2727 : VerifiedNonhalting4 := ⟨c2727M,
  GhostNGram.check_neverHalts c2727M c2727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2727t_closed)⟩
noncomputable def c2728M : Machine 4 := unpackMachine4 16675983237
noncomputable def c2728tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3300ccc330ccc003300c00c3030f0c3c0c
noncomputable def c2728tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7cf10fc73f103c70f1cf30fccff30cf1
noncomputable def c2728tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2728tll c2728tlr
noncomputable def c2728trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff083c2cf08fc2cff4ffd33f7cfd0ff7ffd
noncomputable def c2728trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffcffe33f83fecffbffe
noncomputable def c2728tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2728trl c2728trr
noncomputable def c2728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2728tl c2728tr
noncomputable def c2728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2728t⟩
theorem c2728tll_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728tll.values = true := by
  decide +kernel
theorem c2728tlr_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728tlr.values = true := by
  decide +kernel
theorem c2728tl_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2728tll c2728tlr (by decide +kernel) c2728tll_closed c2728tlr_closed
theorem c2728trl_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728trl.values = true := by
  decide +kernel
theorem c2728trr_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728trr.values = true := by
  decide +kernel
theorem c2728tr_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2728trl c2728trr (by decide +kernel) c2728trl_closed c2728trr_closed
theorem c2728t_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2728tl c2728tr (by decide +kernel) c2728tl_closed c2728tr_closed
noncomputable def c2728 : VerifiedNonhalting4 := ⟨c2728M,
  GhostNGram.check_neverHalts c2728M c2728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2728t_closed)⟩
noncomputable def c2729M : Machine 4 := unpackMachine4 16675983257
noncomputable def c2729tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x688003dad347a0055ae6379000048d00003dff2663d70000aa5347a0055cd0d1b800396c00000000600d158000180347a0025cd00000003281
noncomputable def c2729tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc3dfe39c06882adef601a201eeff800300038970001bfe4c08068800058e346e0025b263d70000ad500000194c08068812dede
noncomputable def c2729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805814213) c2729tl c2729tr
noncomputable def c2729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7bf807b002a00240018000), (unpackWindows 5 3 5 0x1a3d346e03440030000), c2729t⟩
theorem c2729tl_closed : every (GhostNGram.checkLocal c2729M c2729S 2) c2729tl.values = true := by
  decide +kernel
theorem c2729tr_closed : every (GhostNGram.checkLocal c2729M c2729S 2) c2729tr.values = true := by
  decide +kernel
theorem c2729t_closed : every (GhostNGram.checkLocal c2729M c2729S 2) c2729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805814213) c2729tl c2729tr (by decide +kernel) c2729tl_closed c2729tr_closed
noncomputable def c2729 : VerifiedNonhalting4 := ⟨c2729M,
  GhostNGram.check_neverHalts c2729M c2729S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2729t_closed)⟩
noncomputable def c2730M : Machine 4 := unpackMachine4 16675983337
noncomputable def c2730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333fccf030f0cfc33ff00033f3000c3c30f3c0c0c
noncomputable def c2730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcf3e33f8ffe3ff43c20fc4cfd0ff4c3e
noncomputable def c2730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2730tl c2730tr
noncomputable def c2730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2730t⟩
theorem c2730tl_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730tl.values = true := by
  decide +kernel
theorem c2730tr_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730tr.values = true := by
  decide +kernel
theorem c2730t_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2730tl c2730tr (by decide +kernel) c2730tl_closed c2730tr_closed
noncomputable def c2730 : VerifiedNonhalting4 := ⟨c2730M,
  GhostNGram.check_neverHalts c2730M c2730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2730t_closed)⟩
noncomputable def c2731M : Machine 4 := unpackMachine4 16675983357
noncomputable def c2731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4c3df333fcc03c7ff0f033f3000c3c30f3c3f0c
noncomputable def c2731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcf3e33f8ffe3ff43c203f4cfd0ff4c3e
noncomputable def c2731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2731tl c2731tr
noncomputable def c2731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2731t⟩
theorem c2731tl_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731tl.values = true := by
  decide +kernel
theorem c2731tr_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731tr.values = true := by
  decide +kernel
theorem c2731t_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2731tl c2731tr (by decide +kernel) c2731tl_closed c2731tr_closed
noncomputable def c2731 : VerifiedNonhalting4 := ⟨c2731M,
  GhostNGram.check_neverHalts c2731M c2731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2731t_closed)⟩
noncomputable def c2732M : Machine 4 := unpackMachine4 16675983377
noncomputable def c2732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f333fcc03c7ff000c3c30f3c3c0c
noncomputable def c2732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f8ffe03fcc3e0ff4ffd0f08f3e
noncomputable def c2732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2732tl c2732tr
noncomputable def c2732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2732t⟩
theorem c2732tl_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tl.values = true := by
  decide +kernel
theorem c2732tr_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tr.values = true := by
  decide +kernel
theorem c2732t_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2732tl c2732tr (by decide +kernel) c2732tl_closed c2732tr_closed
noncomputable def c2732 : VerifiedNonhalting4 := ⟨c2732M,
  GhostNGram.check_neverHalts c2732M c2732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2732t_closed)⟩
noncomputable def c2733M : Machine 4 := unpackMachine4 16675983437
noncomputable def c2733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c43f133f7cfc00c3c30f0f3ffc
noncomputable def c2733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe03fcc3e3ff7ffd0f08cfe
noncomputable def c2733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2733tl c2733tr
noncomputable def c2733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2733t⟩
theorem c2733tl_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733tl.values = true := by
  decide +kernel
theorem c2733tr_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733tr.values = true := by
  decide +kernel
theorem c2733t_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2733tl c2733tr (by decide +kernel) c2733tl_closed c2733tr_closed
noncomputable def c2733 : VerifiedNonhalting4 := ⟨c2733M,
  GhostNGram.check_neverHalts c2733M c2733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2733t_closed)⟩
noncomputable def c2734M : Machine 4 := unpackMachine4 16675983457
noncomputable def c2734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f10fc7c3df3f3ffc00c3c30f0f3c31
noncomputable def c2734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcfe3ff80ff0f08c3e0ff4ffdfff4cfe
noncomputable def c2734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2734tl c2734tr
noncomputable def c2734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2734t⟩
theorem c2734tl_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tl.values = true := by
  decide +kernel
theorem c2734tr_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tr.values = true := by
  decide +kernel
theorem c2734t_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2734tl c2734tr (by decide +kernel) c2734tl_closed c2734tr_closed
noncomputable def c2734 : VerifiedNonhalting4 := ⟨c2734M,
  GhostNGram.check_neverHalts c2734M c2734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2734t_closed)⟩
noncomputable def c2735M : Machine 4 := unpackMachine4 16675983477
noncomputable def c2735tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca062f88eab7d43362baadf522f8aeab7d43362000df522f880037d400000000600cd480001808bd20000600cd88eab7d4
noncomputable def c2735tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xcd8d5755bd000d55d6ed4cd880755bd8be201d56f5f178003aa50000bade6640668003aa56c5e000ea940030075bb5
noncomputable def c2735tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15432089) c2735tll c2735tlr
noncomputable def c2735trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6c5e0001238000006530200015bccc08066800048e019abaaeb15b17aeabac5019a3aaeb15b178eabac57c5e3aaeb15f17aeabac5
noncomputable def c2735trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32eb76cf019b55d63780030003697000c3addb3df17d5758ae6c5e01d62b9f1780758ae6c5f55d62b806680758de
noncomputable def c2735tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2136612013198) c2735trl c2735trr
noncomputable def c2735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2403258029501) c2735tl c2735tr
noncomputable def c2735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x5d6e3adeaba80755d563aac0018000), (unpackWindows 7 3 5 0x117c4cd8be2f6c5e03340030000), c2735t⟩
theorem c2735tll_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735tll.values = true := by
  decide +kernel
theorem c2735tlr_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735tlr.values = true := by
  decide +kernel
theorem c2735tl_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15432089) c2735tll c2735tlr (by decide +kernel) c2735tll_closed c2735tlr_closed
theorem c2735trl_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735trl.values = true := by
  decide +kernel
theorem c2735trr_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735trr.values = true := by
  decide +kernel
theorem c2735tr_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2136612013198) c2735trl c2735trr (by decide +kernel) c2735trl_closed c2735trr_closed
theorem c2735t_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2403258029501) c2735tl c2735tr (by decide +kernel) c2735tl_closed c2735tr_closed
noncomputable def c2735 : VerifiedNonhalting4 := ⟨c2735M,
  GhostNGram.check_neverHalts c2735M c2735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2735t_closed)⟩
noncomputable def c2736M : Machine 4 := unpackMachine4 16675983537
noncomputable def c2736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f8ffe03fc3c20fc4cfd0ff4c3e
noncomputable def c2736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2736tl c2736tr
noncomputable def c2736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2736t⟩
theorem c2736tl_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736tl.values = true := by
  decide +kernel
theorem c2736tr_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736tr.values = true := by
  decide +kernel
theorem c2736t_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2736tl c2736tr (by decide +kernel) c2736tl_closed c2736tr_closed
noncomputable def c2736 : VerifiedNonhalting4 := ⟨c2736M,
  GhostNGram.check_neverHalts c2736M c2736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2736t_closed)⟩
noncomputable def c2737M : Machine 4 := unpackMachine4 16675983557
noncomputable def c2737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcffe03fcc3e3ff43c233f8cfd03c43f1f3f0030f0c3c3cfff03fd
noncomputable def c2737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2737t⟩
theorem c2737t_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737t.values = true := by
  decide +kernel
noncomputable def c2737 : VerifiedNonhalting4 := ⟨c2737M,
  GhostNGram.check_neverHalts c2737M c2737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2737t_closed)⟩
noncomputable def c2738M : Machine 4 := unpackMachine4 16675983577
noncomputable def c2738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3ff80ff30f83fd0f08cfe0fc7ffc03c7c3c00c3c30f3f0cfd
noncomputable def c2738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2738t⟩
theorem c2738t_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738t.values = true := by
  decide +kernel
noncomputable def c2738 : VerifiedNonhalting4 := ⟨c2738M,
  GhostNGram.check_neverHalts c2738M c2738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2738t_closed)⟩
noncomputable def c2739M : Machine 4 := unpackMachine4 16675983597
noncomputable def c2739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff7ffc03c7c3c00c3c30f3f03f1
noncomputable def c2739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcffefff8cfe30fbc3ef3f80ff
noncomputable def c2739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2739tl c2739tr
noncomputable def c2739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2739t⟩
theorem c2739tl_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739tl.values = true := by
  decide +kernel
theorem c2739tr_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739tr.values = true := by
  decide +kernel
theorem c2739t_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2739tl c2739tr (by decide +kernel) c2739tl_closed c2739tr_closed
noncomputable def c2739 : VerifiedNonhalting4 := ⟨c2739M,
  GhostNGram.check_neverHalts c2739M c2739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2739t_closed)⟩
noncomputable def c2740M : Machine 4 := unpackMachine4 16675991237
noncomputable def c2740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffcff80ff30fb3c23f083fe33f40f1c3c700c00c3c3033303c2
noncomputable def c2740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2740t⟩
theorem c2740t_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740t.values = true := by
  decide +kernel
noncomputable def c2740 : VerifiedNonhalting4 := ⟨c2740M,
  GhostNGram.check_neverHalts c2740M c2740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2740t_closed)⟩
noncomputable def c2741M : Machine 4 := unpackMachine4 16675991277
noncomputable def c2741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c40fdc3f4ccc00c0c30f0c00f1
noncomputable def c2741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff3fe03fcc3ecf08fc2c0f83fe
noncomputable def c2741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2741tl c2741tr
noncomputable def c2741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2741t⟩
theorem c2741tl_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741tl.values = true := by
  decide +kernel
theorem c2741tr_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741tr.values = true := by
  decide +kernel
theorem c2741t_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2741tl c2741tr (by decide +kernel) c2741tl_closed c2741tr_closed
noncomputable def c2741 : VerifiedNonhalting4 := ⟨c2741M,
  GhostNGram.check_neverHalts c2741M c2741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2741t_closed)⟩
noncomputable def c2742M : Machine 4 := unpackMachine4 16675991337
noncomputable def c2742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcccf330f0cf03030cfc33ff00033f3000c3c30f3c0c0c
noncomputable def c2742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff33f83fe3ff83c230f8cfdff300f13ff4f3e
noncomputable def c2742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2742tl c2742tr
noncomputable def c2742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2742t⟩
theorem c2742tl_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742tl.values = true := by
  decide +kernel
theorem c2742tr_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742tr.values = true := by
  decide +kernel
theorem c2742t_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2742tl c2742tr (by decide +kernel) c2742tl_closed c2742tr_closed
noncomputable def c2742 : VerifiedNonhalting4 := ⟨c2742M,
  GhostNGram.check_neverHalts c2742M c2742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2742t_closed)⟩
noncomputable def c2743M : Machine 4 := unpackMachine4 16675991377
noncomputable def c2743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300f13333ccc3f30ff0ffc0cf000c3c30f3c3c0c
noncomputable def c2743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffccfe0ff8ffe30f833e0ff4ffd0f08f3e
noncomputable def c2743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2743tl c2743tr
noncomputable def c2743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2743t⟩
theorem c2743tl_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743tl.values = true := by
  decide +kernel
theorem c2743tr_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743tr.values = true := by
  decide +kernel
theorem c2743t_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2743tl c2743tr (by decide +kernel) c2743tl_closed c2743tr_closed
noncomputable def c2743 : VerifiedNonhalting4 := ⟨c2743M,
  GhostNGram.check_neverHalts c2743M c2743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2743t_closed)⟩
noncomputable def c2744M : Machine 4 := unpackMachine4 16675991437
noncomputable def c2744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff80ff0ff83c230f8ffe33f7cfc03c7c3c00c3c3033f3cfd
noncomputable def c2744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2744t⟩
theorem c2744t_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744t.values = true := by
  decide +kernel
noncomputable def c2744 : VerifiedNonhalting4 := ⟨c2744M,
  GhostNGram.check_neverHalts c2744M c2744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2744t_closed)⟩
noncomputable def c2745M : Machine 4 := unpackMachine4 16675991457
noncomputable def c2745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c30f0f3cfc
noncomputable def c2745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcffefffbcfe0f08c3e33f83fe
noncomputable def c2745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2745tl c2745tr
noncomputable def c2745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2745t⟩
theorem c2745tl_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745tl.values = true := by
  decide +kernel
theorem c2745tr_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745tr.values = true := by
  decide +kernel
theorem c2745t_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2745tl c2745tr (by decide +kernel) c2745tl_closed c2745tr_closed
noncomputable def c2745 : VerifiedNonhalting4 := ⟨c2745M,
  GhostNGram.check_neverHalts c2745M c2745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2745t_closed)⟩
noncomputable def c2746M : Machine 4 := unpackMachine4 16675991477
noncomputable def c2746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff80ff0ff8c3ef0f8ffef3f40f133f4cfc00c3c30f3f03c2
noncomputable def c2746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2746t⟩
theorem c2746t_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746t.values = true := by
  decide +kernel
noncomputable def c2746 : VerifiedNonhalting4 := ⟨c2746M,
  GhostNGram.check_neverHalts c2746M c2746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2746t_closed)⟩
noncomputable def c2747M : Machine 4 := unpackMachine4 16675991537
noncomputable def c2747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0ff8ffe03fcc3e0fc4cfd0f08cfe
noncomputable def c2747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2747tl c2747tr
noncomputable def c2747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2747t⟩
theorem c2747tl_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tl.values = true := by
  decide +kernel
theorem c2747tr_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tr.values = true := by
  decide +kernel
theorem c2747t_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2747tl c2747tr (by decide +kernel) c2747tl_closed c2747tr_closed
noncomputable def c2747 : VerifiedNonhalting4 := ⟨c2747M,
  GhostNGram.check_neverHalts c2747M c2747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2747t_closed)⟩
noncomputable def c2748M : Machine 4 := unpackMachine4 16675991557
noncomputable def c2748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c2748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe03fccfe3ff43c230f83fe
noncomputable def c2748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2748tl c2748tr
noncomputable def c2748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2748t⟩
theorem c2748tl_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tl.values = true := by
  decide +kernel
theorem c2748tr_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tr.values = true := by
  decide +kernel
theorem c2748t_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2748tl c2748tr (by decide +kernel) c2748tl_closed c2748tr_closed
noncomputable def c2748 : VerifiedNonhalting4 := ⟨c2748M,
  GhostNGram.check_neverHalts c2748M c2748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2748t_closed)⟩
noncomputable def c2749M : Machine 4 := unpackMachine4 16675991577
noncomputable def c2749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f08c3e0ff80f100c3c3033f0cfd
noncomputable def c2749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2749t⟩
theorem c2749t_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749t.values = true := by
  decide +kernel
noncomputable def c2749 : VerifiedNonhalting4 := ⟨c2749M,
  GhostNGram.check_neverHalts c2749M c2749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2749t_closed)⟩
noncomputable def c2750M : Machine 4 := unpackMachine4 16675991597
noncomputable def c2750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f8cfdf3f43c233f3cfc00c3c30f0f00f1
noncomputable def c2750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffff80fff3f83fe3ff8cff
noncomputable def c2750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2750tl c2750tr
noncomputable def c2750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2750t⟩
theorem c2750tl_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750tl.values = true := by
  decide +kernel
theorem c2750tr_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750tr.values = true := by
  decide +kernel
theorem c2750t_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2750tl c2750tr (by decide +kernel) c2750tl_closed c2750tr_closed
noncomputable def c2750 : VerifiedNonhalting4 := ⟨c2750M,
  GhostNGram.check_neverHalts c2750M c2750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2750t_closed)⟩
noncomputable def c2751M : Machine 4 := unpackMachine4 16675999237
noncomputable def c2751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c2f3f43c2f3c70f133c4cfdf333c0c3333c3000c3030c0300f1
noncomputable def c2751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffc0ffc3ff3ff3ff83fecff8cfeff08c3ef3fbffe
noncomputable def c2751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2751tl c2751tr
noncomputable def c2751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2751t⟩
theorem c2751tl_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tl.values = true := by
  decide +kernel
theorem c2751tr_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tr.values = true := by
  decide +kernel
theorem c2751t_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2751tl c2751tr (by decide +kernel) c2751tl_closed c2751tr_closed
noncomputable def c2751 : VerifiedNonhalting4 := ⟨c2751M,
  GhostNGram.check_neverHalts c2751M c2751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2751t_closed)⟩
noncomputable def c2752M : Machine 4 := unpackMachine4 16675999337
noncomputable def c2752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff0f08c3e33fbc0c03c400c00c3c303030cfd
noncomputable def c2752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2752t⟩
theorem c2752t_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752t.values = true := by
  decide +kernel
noncomputable def c2752 : VerifiedNonhalting4 := ⟨c2752M,
  GhostNGram.check_neverHalts c2752M c2752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2752t_closed)⟩
noncomputable def c2753M : Machine 4 := unpackMachine4 16675999357
noncomputable def c2753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3c230f8cfe03c4c3d00c3c30f030cfd
noncomputable def c2753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2753t⟩
theorem c2753t_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753t.values = true := by
  decide +kernel
noncomputable def c2753 : VerifiedNonhalting4 := ⟨c2753M,
  GhostNGram.check_neverHalts c2753M c2753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2753t_closed)⟩
noncomputable def c2754M : Machine 4 := unpackMachine4 16675999377
noncomputable def c2754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3e33f80ff03c4cfd00c3c30f0303c2
noncomputable def c2754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2754t⟩
theorem c2754t_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754t.values = true := by
  decide +kernel
noncomputable def c2754 : VerifiedNonhalting4 := ⟨c2754M,
  GhostNGram.check_neverHalts c2754M c2754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2754t_closed)⟩
noncomputable def c2755M : Machine 4 := unpackMachine4 16675999437
noncomputable def c2755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff03fccfef3f83ff0f08cfdf3f7c3c00c3c3003c4c3e
noncomputable def c2755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2755t⟩
theorem c2755t_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755t.values = true := by
  decide +kernel
noncomputable def c2755 : VerifiedNonhalting4 := ⟨c2755M,
  GhostNGram.check_neverHalts c2755M c2755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2755t_closed)⟩
noncomputable def c2756M : Machine 4 := unpackMachine4 16675999457
noncomputable def c2756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff3f8c3e33f80fff3f40f133f7c3c00c3c30f0c43c2
noncomputable def c2756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2756t⟩
theorem c2756t_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756t.values = true := by
  decide +kernel
noncomputable def c2756 : VerifiedNonhalting4 := ⟨c2756M,
  GhostNGram.check_neverHalts c2756M c2756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2756t_closed)⟩
noncomputable def c2757M : Machine 4 := unpackMachine4 16675999537
noncomputable def c2757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe03fcc3e0fc4cfd0f08cfe
noncomputable def c2757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2757tl c2757tr
noncomputable def c2757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2757t⟩
theorem c2757tl_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tl.values = true := by
  decide +kernel
theorem c2757tr_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tr.values = true := by
  decide +kernel
theorem c2757t_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2757tl c2757tr (by decide +kernel) c2757tl_closed c2757tr_closed
noncomputable def c2757 : VerifiedNonhalting4 := ⟨c2757M,
  GhostNGram.check_neverHalts c2757M c2757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2757t_closed)⟩
noncomputable def c2758M : Machine 4 := unpackMachine4 16675999557
noncomputable def c2758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3e33f80ff03c4cfd00c3c30f0f03c2
noncomputable def c2758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2758t⟩
theorem c2758t_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758t.values = true := by
  decide +kernel
noncomputable def c2758 : VerifiedNonhalting4 := ⟨c2758M,
  GhostNGram.check_neverHalts c2758M c2758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2758t_closed)⟩
noncomputable def c2759M : Machine 4 := unpackMachine4 16675999577
noncomputable def c2759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3e33f80ff03c4cfd00c3c30f0f03c2
noncomputable def c2759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2759t⟩
theorem c2759t_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759t.values = true := by
  decide +kernel
noncomputable def c2759 : VerifiedNonhalting4 := ⟨c2759M,
  GhostNGram.check_neverHalts c2759M c2759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2759t_closed)⟩
noncomputable def c2760M : Machine 4 := unpackMachine4 16675999597
noncomputable def c2760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbcfd0f080f100c3c30f0f0cfd
noncomputable def c2760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff33fbcfe03ffcff
noncomputable def c2760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2760tl c2760tr
noncomputable def c2760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2760t⟩
theorem c2760tl_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760tl.values = true := by
  decide +kernel
theorem c2760tr_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760tr.values = true := by
  decide +kernel
theorem c2760t_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2760tl c2760tr (by decide +kernel) c2760tl_closed c2760tr_closed
noncomputable def c2760 : VerifiedNonhalting4 := ⟨c2760M,
  GhostNGram.check_neverHalts c2760M c2760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2760t_closed)⟩
noncomputable def c2761M : Machine 4 := unpackMachine4 16679055237
noncomputable def c2761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3343c2f3c7c0d33340f1c3c700c00c3030f0c4cf1
noncomputable def c2761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff3fe3ffbffe33fbcfe3f0bfc230f83fe
noncomputable def c2761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2761tl c2761tr
noncomputable def c2761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2761t⟩
theorem c2761tl_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761tl.values = true := by
  decide +kernel
theorem c2761tr_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761tr.values = true := by
  decide +kernel
theorem c2761t_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2761tl c2761tr (by decide +kernel) c2761tl_closed c2761tr_closed
noncomputable def c2761 : VerifiedNonhalting4 := ⟨c2761M,
  GhostNGram.check_neverHalts c2761M c2761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2761t_closed)⟩
noncomputable def c2762M : Machine 4 := unpackMachine4 16679055337
noncomputable def c2762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1f037c3103c4cf1f0c000c00c303030c300c
noncomputable def c2762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3fe3ffbffe30f8cfe3337ccd0f0bcfe
noncomputable def c2762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2762tl c2762tr
noncomputable def c2762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2762t⟩
theorem c2762tl_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762tl.values = true := by
  decide +kernel
theorem c2762tr_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762tr.values = true := by
  decide +kernel
theorem c2762t_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2762tl c2762tr (by decide +kernel) c2762tl_closed c2762tr_closed
noncomputable def c2762 : VerifiedNonhalting4 := ⟨c2762M,
  GhostNGram.check_neverHalts c2762M c2762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2762t_closed)⟩
noncomputable def c2763M : Machine 4 := unpackMachine4 16679055357
noncomputable def c2763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034cf1f3c4c0d30c7c3100c3030c0300f1
noncomputable def c2763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3fe3ffbffe03f8cfef3343c230fbcfe
noncomputable def c2763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2763tl c2763tr
noncomputable def c2763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2763t⟩
theorem c2763tl_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763tl.values = true := by
  decide +kernel
theorem c2763tr_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763tr.values = true := by
  decide +kernel
theorem c2763t_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2763tl c2763tr (by decide +kernel) c2763tl_closed c2763tr_closed
noncomputable def c2763 : VerifiedNonhalting4 := ⟨c2763M,
  GhostNGram.check_neverHalts c2763M c2763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2763t_closed)⟩
noncomputable def c2764M : Machine 4 := unpackMachine4 16679055437
noncomputable def c2764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc334ccdf034cf1f3c40cd03c703cf0c4c3000c303000f30f1
noncomputable def c2764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcffe0ffb3fefff8c3e33f8fc20f0b3c2ff0bcfe
noncomputable def c2764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2764tl c2764tr
noncomputable def c2764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2764t⟩
theorem c2764tl_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764tl.values = true := by
  decide +kernel
theorem c2764tr_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764tr.values = true := by
  decide +kernel
theorem c2764t_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2764tl c2764tr (by decide +kernel) c2764tl_closed c2764tr_closed
noncomputable def c2764 : VerifiedNonhalting4 := ⟨c2764M,
  GhostNGram.check_neverHalts c2764M c2764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2764t_closed)⟩
noncomputable def c2765M : Machine 4 := unpackMachine4 16679055457
noncomputable def c2765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3343c2f037cf13034ccdc3c7c3103c703c00c303030c4cf1
noncomputable def c2765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcffe0ffb3fefffb0fe33f8c3e3f0bfc203fbcfe
noncomputable def c2765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2765tl c2765tr
noncomputable def c2765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2765t⟩
theorem c2765tl_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tl.values = true := by
  decide +kernel
theorem c2765tr_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tr.values = true := by
  decide +kernel
theorem c2765t_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2765tl c2765tr (by decide +kernel) c2765tl_closed c2765tr_closed
noncomputable def c2765 : VerifiedNonhalting4 := ⟨c2765M,
  GhostNGram.check_neverHalts c2765M c2765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2765t_closed)⟩
noncomputable def c2766M : Machine 4 := unpackMachine4 16679055537
noncomputable def c2766tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c40f133c73fcc3f03fcf0c703c3fc3ff0f3c0030c0c0cf00fc00fc
noncomputable def c2766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffff80ff0ff8cfef3f8ffe0f08fcdff37ccdf034ccd0f34c3e
noncomputable def c2766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2766tl c2766tr
noncomputable def c2766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2766t⟩
theorem c2766tl_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766tl.values = true := by
  decide +kernel
theorem c2766tr_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766tr.values = true := by
  decide +kernel
theorem c2766t_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2766tl c2766tr (by decide +kernel) c2766tl_closed c2766tr_closed
noncomputable def c2766 : VerifiedNonhalting4 := ⟨c2766M,
  GhostNGram.check_neverHalts c2766M c2766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2766t_closed)⟩
noncomputable def c2767M : Machine 4 := unpackMachine4 16679055557
noncomputable def c2767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd33c7cf1f037c3100c3030c0f00f1
noncomputable def c2767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcffefffbcfe0f08c3e33f83fe
noncomputable def c2767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2767tl c2767tr
noncomputable def c2767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2767t⟩
theorem c2767tl_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767tl.values = true := by
  decide +kernel
theorem c2767tr_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767tr.values = true := by
  decide +kernel
theorem c2767t_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2767tl c2767tr (by decide +kernel) c2767tl_closed c2767tr_closed
noncomputable def c2767 : VerifiedNonhalting4 := ⟨c2767M,
  GhostNGram.check_neverHalts c2767M c2767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2767t_closed)⟩
noncomputable def c2768M : Machine 4 := unpackMachine4 16743063217
noncomputable def c2768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08c02330bcc203c70f100c3031f0c7c0d
noncomputable def c2768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc00f03f03fccfe3f0bfc230fbcfe
noncomputable def c2768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2768tl c2768tr
noncomputable def c2768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2768t⟩
theorem c2768tl_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tl.values = true := by
  decide +kernel
theorem c2768tr_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tr.values = true := by
  decide +kernel
theorem c2768t_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2768tl c2768tr (by decide +kernel) c2768tl_closed c2768tr_closed
noncomputable def c2768 : VerifiedNonhalting4 := ⟨c2768M,
  GhostNGram.check_neverHalts c2768M c2768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2768t_closed)⟩
noncomputable def c2769M : Machine 4 := unpackMachine4 17383063217
noncomputable def c2769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30b0c2c337c0d0334c02c3c7c3103c403100c0c30c0c400d
noncomputable def c2769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03ff3fb033c0fffc230fb3c2f3083c23f08cfe
noncomputable def c2769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2769tl c2769tr
noncomputable def c2769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2769t⟩
theorem c2769tl_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769tl.values = true := by
  decide +kernel
theorem c2769tr_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769tr.values = true := by
  decide +kernel
theorem c2769t_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2769tl c2769tr (by decide +kernel) c2769tl_closed c2769tr_closed
noncomputable def c2769 : VerifiedNonhalting4 := ⟨c2769M,
  GhostNGram.check_neverHalts c2769M c2769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2769t_closed)⟩
noncomputable def c2770M : Machine 4 := unpackMachine4 16743071217
noncomputable def c2770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fc00303fccfeff08c3ef3fb3c2c0083c2c3c4030f0c40f1f034fc2
noncomputable def c2770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2770t⟩
theorem c2770t_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770t.values = true := by
  decide +kernel
noncomputable def c2770 : VerifiedNonhalting4 := ⟨c2770M,
  GhostNGram.check_neverHalts c2770M c2770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2770t_closed)⟩
noncomputable def c2771M : Machine 4 := unpackMachine4 17383071217
noncomputable def c2771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0083c2f0340cdc3340f1c3c4c3100c0c30f0c4c0d
noncomputable def c2771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fccfef3f803330f80fe3f0bfc200fb0fe
noncomputable def c2771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2771tl c2771tr
noncomputable def c2771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2771t⟩
theorem c2771tl_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771tl.values = true := by
  decide +kernel
theorem c2771tr_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771tr.values = true := by
  decide +kernel
theorem c2771t_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2771tl c2771tr (by decide +kernel) c2771tl_closed c2771tr_closed
noncomputable def c2771 : VerifiedNonhalting4 := ⟨c2771M,
  GhostNGram.check_neverHalts c2771M c2771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2771t_closed)⟩
noncomputable def c2772M : Machine 4 := unpackMachine4 16743079217
noncomputable def c2772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc00c0ff33fbfc230fbcfecf0bc0d0f080f100c3c31c3c4fc2
noncomputable def c2772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2772t⟩
theorem c2772t_closed : every (GhostNGram.checkLocal c2772M c2772S 1) c2772t.values = true := by
  decide +kernel
noncomputable def c2772 : VerifiedNonhalting4 := ⟨c2772M,
  GhostNGram.check_neverHalts c2772M c2772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2772t_closed)⟩
noncomputable def c2773M : Machine 4 := unpackMachine4 17383079217
noncomputable def c2773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf080cdc334c0203c70f100c0c30f0c7c0d
noncomputable def c2773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0cc03f03fccfe3f0bfc230fbcfe
noncomputable def c2773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2773tl c2773tr
noncomputable def c2773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2773t⟩
theorem c2773tl_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773tl.values = true := by
  decide +kernel
theorem c2773tr_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773tr.values = true := by
  decide +kernel
theorem c2773t_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2773tl c2773tr (by decide +kernel) c2773tl_closed c2773tr_closed
noncomputable def c2773 : VerifiedNonhalting4 := ⟨c2773M,
  GhostNGram.check_neverHalts c2773M c2773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2773t_closed)⟩
noncomputable def c2774M : Machine 4 := unpackMachine4 16679095237
noncomputable def c2774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf10fc7c310c30f0c03c43f0cfc00f000c3030c3c0c0c
noncomputable def c2774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff33f83fe3ffbfcd0f0bccdf034ccd3f34c3e
noncomputable def c2774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2774tl c2774tr
noncomputable def c2774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2774t⟩
theorem c2774tl_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tl.values = true := by
  decide +kernel
theorem c2774tr_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tr.values = true := by
  decide +kernel
theorem c2774t_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2774tl c2774tr (by decide +kernel) c2774tl_closed c2774tr_closed
noncomputable def c2774 : VerifiedNonhalting4 := ⟨c2774M,
  GhostNGram.check_neverHalts c2774M c2774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2774t_closed)⟩
noncomputable def c2775M : Machine 4 := unpackMachine4 16679095337
noncomputable def c2775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c230f8cfef0c40f100c000c3033c0d
noncomputable def c2775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2775t⟩
theorem c2775t_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775t.values = true := by
  decide +kernel
noncomputable def c2775 : VerifiedNonhalting4 := ⟨c2775M,
  GhostNGram.check_neverHalts c2775M c2775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2775t_closed)⟩
noncomputable def c2776M : Machine 4 := unpackMachine4 16679095357
noncomputable def c2776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c230f8cfe03c400d00c0c0cf0c7c0d
noncomputable def c2776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2776t⟩
theorem c2776t_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776t.values = true := by
  decide +kernel
noncomputable def c2776 : VerifiedNonhalting4 := ⟨c2776M,
  GhostNGram.check_neverHalts c2776M c2776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2776t_closed)⟩
noncomputable def c2777M : Machine 4 := unpackMachine4 16679095437
noncomputable def c2777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f13cf0c3c0cf3c313fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c2777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff33f8c3e3cf8ffeff343cd3f34ccdf037f0df3343c2
noncomputable def c2777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2777tl c2777tr
noncomputable def c2777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2777t⟩
theorem c2777tl_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tl.values = true := by
  decide +kernel
theorem c2777tr_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tr.values = true := by
  decide +kernel
theorem c2777t_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2777tl c2777tr (by decide +kernel) c2777tl_closed c2777tr_closed
noncomputable def c2777 : VerifiedNonhalting4 := ⟨c2777M,
  GhostNGram.check_neverHalts c2777M c2777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2777t_closed)⟩
noncomputable def c2778M : Machine 4 := unpackMachine4 16679095457
noncomputable def c2778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f08c3e33f80f100c0c3cf0c7c0d
noncomputable def c2778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2778t⟩
theorem c2778t_closed : every (GhostNGram.checkLocal c2778M c2778S 1) c2778t.values = true := by
  decide +kernel
noncomputable def c2778 : VerifiedNonhalting4 := ⟨c2778M,
  GhostNGram.check_neverHalts c2778M c2778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2778t_closed)⟩
noncomputable def c2779M : Machine 4 := unpackMachine4 16679095537
noncomputable def c2779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1ffc7f3103c7cf13cf00fc00c03f030f3c31
noncomputable def c2779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfe3ff80ff0f08c3efc37ccdff34f3e
noncomputable def c2779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2779tl c2779tr
noncomputable def c2779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2779t⟩
theorem c2779tl_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779tl.values = true := by
  decide +kernel
theorem c2779tr_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779tr.values = true := by
  decide +kernel
theorem c2779t_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2779tl c2779tr (by decide +kernel) c2779tl_closed c2779tr_closed
noncomputable def c2779 : VerifiedNonhalting4 := ⟨c2779M,
  GhostNGram.check_neverHalts c2779M c2779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2779t_closed)⟩
noncomputable def c2780M : Machine 4 := unpackMachine4 16679095557
noncomputable def c2780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0dfcc40f1f3c4f3c00c033030f3c31
noncomputable def c2780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccfe3ff8c3e0337ccd0f08f3e
noncomputable def c2780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2780tl c2780tr
noncomputable def c2780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2780t⟩
theorem c2780tl_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780tl.values = true := by
  decide +kernel
theorem c2780tr_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780tr.values = true := by
  decide +kernel
theorem c2780t_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2780tl c2780tr (by decide +kernel) c2780tl_closed c2780tr_closed
noncomputable def c2780 : VerifiedNonhalting4 := ⟨c2780M,
  GhostNGram.check_neverHalts c2780M c2780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2780t_closed)⟩
noncomputable def c2781M : Machine 4 := unpackMachine4 16679095597
noncomputable def c2781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f08c3e33f80f100c0c3cf0c7c0d
noncomputable def c2781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2781t⟩
theorem c2781t_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781t.values = true := by
  decide +kernel
noncomputable def c2781 : VerifiedNonhalting4 := ⟨c2781M,
  GhostNGram.check_neverHalts c2781M c2781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2781t_closed)⟩
noncomputable def c2782M : Machine 4 := unpackMachine4 16743103217
noncomputable def c2782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc020308c0d003700df037c3103c703100c003130c70f1
noncomputable def c2782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03f33fb003c0fcc3e03fb3c233083c23f0b0fe
noncomputable def c2782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2782tl c2782tr
noncomputable def c2782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2782t⟩
theorem c2782tl_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782tl.values = true := by
  decide +kernel
theorem c2782tr_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782tr.values = true := by
  decide +kernel
theorem c2782t_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2782tl c2782tr (by decide +kernel) c2782tl_closed c2782tr_closed
noncomputable def c2782 : VerifiedNonhalting4 := ⟨c2782M,
  GhostNGram.check_neverHalts c2782M c2782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2782t_closed)⟩
noncomputable def c2783M : Machine 4 := unpackMachine4 17383103217
noncomputable def c2783tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6c27a7e9ea1b098dfa7a86c26f7e9ea1b09807a7a800000000601b0980001806c260001ea1b0981fa7a8
noncomputable def c2783tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6c26fd3dfa1b09e9ef7e86c263d3dfa1b098def7e86c26003dfa1b09806f7e86c2607bdfa1b09bdef7e8
noncomputable def c2783tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1857976023016) c2783tlll c2783tllr
noncomputable def c2783tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19a37eab04066807aac1019a07eab040002adca990000000ca04cdc80005150001a55aa640030156e35
noncomputable def c2783tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3361a7bf534cd80defd4d3360f7bf534cd8006fd4d019ba7eab04cd80003d4d3360003f534cd801efd4d
noncomputable def c2783tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27579624129) c2783tlrl c2783tlrr
noncomputable def c2783tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 881676255873) c2783tll c2783tlr
noncomputable def c2783trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc3d2adf406fe9fa555019a002ad9406f8dfa5553360fd3f53406f807a55501be07e955406fbdfa555
noncomputable def c2783trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19a002a1680030f55fb6000cfd57ed8066800048e00000194c080002ad530200016e54c080668005ca6
noncomputable def c2783trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 871672701) c2783trll c2783trlr
noncomputable def c2783trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3360fd2a76ccd8000a9db33603d2a76c00369566d73361a7ea6ac00301566d7000cab71b5ccd80dfa9ab336001ea6accd801fa9ab000c000da5c066bf4a85a019a055a1c8066e956872336000026accd83dfa9ab
noncomputable def c2783tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27530668122) c2783trl c2783trr
noncomputable def c2783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 882631834957) c2783tl c2783tr
noncomputable def c2783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 5 0x2adcd3f4f7e86fd01fa00f5a5580ab3f4f1e9fa7bdef78def03de01bc007bf4a1e9400280018000), (unpackWindows 4 3 5 0x336003340030000), c2783t⟩
theorem c2783tlll_closed : every (GhostNGram.checkLocal c2783M c2783S 2) c2783tlll.values = true := by
  decide +kernel
theorem c2783tllr_closed : every (GhostNGram.checkLocal c2783M c2783S 2) c2783tllr.values = true := by
  decide +kernel
theorem c2783tll_closed : every (GhostNGram.checkLocal c2783M c2783S 2) c2783tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1857976023016) c2783tlll c2783tllr (by decide +kernel) c2783tlll_closed c2783tllr_closed
theorem c2783tlrl_closed : every (GhostNGram.checkLocal c2783M c2783S 2) c2783tlrl.values = true := by
  decide +kernel
theorem c2783tlrr_closed : every (GhostNGram.checkLocal c2783M c2783S 2) c2783tlrr.values = true := by
  decide +kernel
theorem c2783tlr_closed : every (GhostNGram.checkLocal c2783M c2783S 2) c2783tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27579624129) c2783tlrl c2783tlrr (by decide +kernel) c2783tlrl_closed c2783tlrr_closed
theorem c2783tl_closed : every (GhostNGram.checkLocal c2783M c2783S 2) c2783tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 881676255873) c2783tll c2783tlr (by decide +kernel) c2783tll_closed c2783tlr_closed
theorem c2783trll_closed : every (GhostNGram.checkLocal c2783M c2783S 2) c2783trll.values = true := by
  decide +kernel
theorem c2783trlr_closed : every (GhostNGram.checkLocal c2783M c2783S 2) c2783trlr.values = true := by
  decide +kernel
theorem c2783trl_closed : every (GhostNGram.checkLocal c2783M c2783S 2) c2783trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 871672701) c2783trll c2783trlr (by decide +kernel) c2783trll_closed c2783trlr_closed
theorem c2783trr_closed : every (GhostNGram.checkLocal c2783M c2783S 2) c2783trr.values = true := by
  decide +kernel
theorem c2783tr_closed : every (GhostNGram.checkLocal c2783M c2783S 2) c2783tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27530668122) c2783trl c2783trr (by decide +kernel) c2783trl_closed c2783trr_closed
theorem c2783t_closed : every (GhostNGram.checkLocal c2783M c2783S 2) c2783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 882631834957) c2783tl c2783tr (by decide +kernel) c2783tl_closed c2783tr_closed
noncomputable def c2783 : VerifiedNonhalting4 := ⟨c2783M,
  GhostNGram.check_neverHalts c2783M c2783S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2783t_closed)⟩
noncomputable def c2784M : Machine 4 := unpackMachine4 16679111217
noncomputable def c2784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e33fbc0d00c3c3103c43c2
noncomputable def c2784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2784t⟩
theorem c2784t_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784t.values = true := by
  decide +kernel
noncomputable def c2784 : VerifiedNonhalting4 := ⟨c2784M,
  GhostNGram.check_neverHalts c2784M c2784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2784t_closed)⟩
noncomputable def c2785M : Machine 4 := unpackMachine4 16743119217
noncomputable def c2785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2f0083c2cf0b0f100c3c3103c7c0d
noncomputable def c2785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc3f03ff00330f8cfef3f8c3f
noncomputable def c2785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2785tl c2785tr
noncomputable def c2785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2785t⟩
theorem c2785tl_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785tl.values = true := by
  decide +kernel
theorem c2785tr_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785tr.values = true := by
  decide +kernel
theorem c2785t_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2785tl c2785tr (by decide +kernel) c2785tl_closed c2785tr_closed
noncomputable def c2785 : VerifiedNonhalting4 := ⟨c2785M,
  GhostNGram.check_neverHalts c2785M c2785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2785t_closed)⟩
noncomputable def c2786M : Machine 4 := unpackMachine4 17383119217
noncomputable def c2786tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d0337c3103c70f1f3c0ff000c0c3033c3ff0
noncomputable def c2786tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0bc02330bcc23f37fcdf3343cdcf34c02
noncomputable def c2786tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2786tll c2786tlr
noncomputable def c2786trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccf0330ccf33333fbcfe3f0bfc230f8ffe
noncomputable def c2786trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffccfcf3f30ffc3f0cfff3f
noncomputable def c2786tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c2786trl c2786trr
noncomputable def c2786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2786tl c2786tr
noncomputable def c2786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2786t⟩
theorem c2786tll_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786tll.values = true := by
  decide +kernel
theorem c2786tlr_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786tlr.values = true := by
  decide +kernel
theorem c2786tl_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2786tll c2786tlr (by decide +kernel) c2786tll_closed c2786tlr_closed
theorem c2786trl_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786trl.values = true := by
  decide +kernel
theorem c2786trr_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786trr.values = true := by
  decide +kernel
theorem c2786tr_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c2786trl c2786trr (by decide +kernel) c2786trl_closed c2786trr_closed
theorem c2786t_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2786tl c2786tr (by decide +kernel) c2786tl_closed c2786tr_closed
noncomputable def c2786 : VerifiedNonhalting4 := ⟨c2786M,
  GhostNGram.check_neverHalts c2786M c2786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2786t_closed)⟩
noncomputable def c2787M : Machine 4 := unpackMachine4 17703119217
noncomputable def c2787tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c2ccf0b33cd3c00803c2003c4f00d000c0f0f03c0c433cd
noncomputable def c2787tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303fc0f3f33cfc00fff00cc303fcc0f830fecc3fb303f
noncomputable def c2787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2787tl c2787tr
noncomputable def c2787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c2787t⟩
theorem c2787tl_closed : every (GhostNGram.checkLocal c2787M c2787S 2) c2787tl.values = true := by
  decide +kernel
theorem c2787tr_closed : every (GhostNGram.checkLocal c2787M c2787S 2) c2787tr.values = true := by
  decide +kernel
theorem c2787t_closed : every (GhostNGram.checkLocal c2787M c2787S 2) c2787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2787tl c2787tr (by decide +kernel) c2787tl_closed c2787tr_closed
noncomputable def c2787 : VerifiedNonhalting4 := ⟨c2787M,
  GhostNGram.check_neverHalts c2787M c2787S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2787t_closed)⟩
noncomputable def c2788M : Machine 4 := unpackMachine4 16679135237
noncomputable def c2788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c4cf1f3c7c0c00c3030f0c3c31
noncomputable def c2788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0ff8ffefff8cfef3f43c230fbcfe
noncomputable def c2788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2788tl c2788tr
noncomputable def c2788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2788t⟩
theorem c2788tl_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788tl.values = true := by
  decide +kernel
theorem c2788tr_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788tr.values = true := by
  decide +kernel
theorem c2788t_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2788tl c2788tr (by decide +kernel) c2788tl_closed c2788tr_closed
noncomputable def c2788 : VerifiedNonhalting4 := ⟨c2788M,
  GhostNGram.check_neverHalts c2788M c2788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2788t_closed)⟩
noncomputable def c2789M : Machine 4 := unpackMachine4 16679135337
noncomputable def c2789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33fbcfe0f08cfdf3f4c3e03c7c0cf0c400c00c3c303033c3d
noncomputable def c2789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2789t⟩
theorem c2789t_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789t.values = true := by
  decide +kernel
noncomputable def c2789 : VerifiedNonhalting4 := ⟨c2789M,
  GhostNGram.check_neverHalts c2789M c2789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2789t_closed)⟩
noncomputable def c2790M : Machine 4 := unpackMachine4 16679135357
noncomputable def c2790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f80ff30fbcfd0f08cfef0f40f130f7c0c00c3c30f0c4cfd
noncomputable def c2790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2790t⟩
theorem c2790t_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790t.values = true := by
  decide +kernel
noncomputable def c2790 : VerifiedNonhalting4 := ⟨c2790M,
  GhostNGram.check_neverHalts c2790M c2790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2790t_closed)⟩
noncomputable def c2791M : Machine 4 := unpackMachine4 16679135377
noncomputable def c2791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f80fff0f83c230f8cfe33f40f1f0f7c0c00c3c30f0c7cfd
noncomputable def c2791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2791t⟩
theorem c2791t_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791t.values = true := by
  decide +kernel
noncomputable def c2791 : VerifiedNonhalting4 := ⟨c2791M,
  GhostNGram.check_neverHalts c2791M c2791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2791t_closed)⟩
noncomputable def c2792M : Machine 4 := unpackMachine4 16679135437
noncomputable def c2792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe03fcc3ef3f43c233f80f1f0f7c3c00c3c30f0c4cfd
noncomputable def c2792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2792t⟩
theorem c2792t_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792t.values = true := by
  decide +kernel
noncomputable def c2792 : VerifiedNonhalting4 := ⟨c2792M,
  GhostNGram.check_neverHalts c2792M c2792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2792t_closed)⟩
noncomputable def c2793M : Machine 4 := unpackMachine4 16679135457
noncomputable def c2793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe03fcc3ef3f43c233f80f1f0f7c3c00c3c30f0c4cfd
noncomputable def c2793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2793t⟩
theorem c2793t_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793t.values = true := by
  decide +kernel
noncomputable def c2793 : VerifiedNonhalting4 := ⟨c2793M,
  GhostNGram.check_neverHalts c2793M c2793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2793t_closed)⟩
noncomputable def c2794M : Machine 4 := unpackMachine4 16679135537
noncomputable def c2794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c2794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffccfef3f8ffefff43c2f0f4cfdf3f4c3e
noncomputable def c2794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2794tl c2794tr
noncomputable def c2794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2794t⟩
theorem c2794tl_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794tl.values = true := by
  decide +kernel
theorem c2794tr_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794tr.values = true := by
  decide +kernel
theorem c2794t_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2794tl c2794tr (by decide +kernel) c2794tl_closed c2794tr_closed
noncomputable def c2794 : VerifiedNonhalting4 := ⟨c2794M,
  GhostNGram.check_neverHalts c2794M c2794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2794t_closed)⟩
noncomputable def c2795M : Machine 4 := unpackMachine4 16679135557
noncomputable def c2795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe03fcc3ef3f43c233f80f1f0f7c3c00c3c30f0c4cfd
noncomputable def c2795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2795t⟩
theorem c2795t_closed : every (GhostNGram.checkLocal c2795M c2795S 1) c2795t.values = true := by
  decide +kernel
noncomputable def c2795 : VerifiedNonhalting4 := ⟨c2795M,
  GhostNGram.check_neverHalts c2795M c2795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2795t_closed)⟩
noncomputable def c2796M : Machine 4 := unpackMachine4 16679135577
noncomputable def c2796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe03fcc3ef3f43c233f80f1f0f7c3c00c3c30f0c4cfd
noncomputable def c2796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2796t⟩
theorem c2796t_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796t.values = true := by
  decide +kernel
noncomputable def c2796 : VerifiedNonhalting4 := ⟨c2796M,
  GhostNGram.check_neverHalts c2796M c2796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2796t_closed)⟩
noncomputable def c2797M : Machine 4 := unpackMachine4 16679135597
noncomputable def c2797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fccfe30fbc3ef3fbcfdf0f4cfdf0c4030f0c3c3c03c43c2
noncomputable def c2797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2797t⟩
theorem c2797t_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797t.values = true := by
  decide +kernel
noncomputable def c2797 : VerifiedNonhalting4 := ⟨c2797M,
  GhostNGram.check_neverHalts c2797M c2797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2797t_closed)⟩
noncomputable def c2798M : Machine 4 := unpackMachine4 16679143217
noncomputable def c2798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f8cfef3fbc3d00c3c3103c43c2
noncomputable def c2798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2798t⟩
theorem c2798t_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798t.values = true := by
  decide +kernel
noncomputable def c2798 : VerifiedNonhalting4 := ⟨c2798M,
  GhostNGram.check_neverHalts c2798M c2798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2798t_closed)⟩
noncomputable def c2799M : Machine 4 := unpackMachine4 16743151217
noncomputable def c2799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff00303fccfeff08c3ef3fb3c2f0083c2c3c4030f0c40f1f0f4fc2
noncomputable def c2799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2799t⟩
theorem c2799t_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799t.values = true := by
  decide +kernel
noncomputable def c2799 : VerifiedNonhalting4 := ⟨c2799M,
  GhostNGram.check_neverHalts c2799M c2799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2799t_closed)⟩
noncomputable def c2800M : Machine 4 := unpackMachine4 17383151217
noncomputable def c2800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f0f40fdc3f40f100c0c30f0c70f1
noncomputable def c2800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff3fb03303fcc3ecf08fc2ff08cfe
noncomputable def c2800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2800tl c2800tr
noncomputable def c2800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2800t⟩
theorem c2800tl_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800tl.values = true := by
  decide +kernel
theorem c2800tr_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800tr.values = true := by
  decide +kernel
theorem c2800t_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2800tl c2800tr (by decide +kernel) c2800tl_closed c2800tr_closed
noncomputable def c2800 : VerifiedNonhalting4 := ⟨c2800M,
  GhostNGram.check_neverHalts c2800M c2800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2800t_closed)⟩
noncomputable def c2801M : Machine 4 := unpackMachine4 16743159217
noncomputable def c2801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c2cf0bcfdf0f4cfdf00b0f133c7c3100c303003c7cf1
noncomputable def c2801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ffc03fffb003f0fc3fecff8cfeff08c3ef3f8ffe
noncomputable def c2801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2801tl c2801tr
noncomputable def c2801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2801t⟩
theorem c2801tl_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801tl.values = true := by
  decide +kernel
theorem c2801tr_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801tr.values = true := by
  decide +kernel
theorem c2801t_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2801tl c2801tr (by decide +kernel) c2801tl_closed c2801tr_closed
noncomputable def c2801 : VerifiedNonhalting4 := ⟨c2801M,
  GhostNGram.check_neverHalts c2801M c2801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2801t_closed)⟩
noncomputable def c2802M : Machine 4 := unpackMachine4 17383159217
noncomputable def c2802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f7c0203f70fd33f40f1c3c7c3000c0c30f0c7c3d
noncomputable def c2802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0fff0ccc3ff0fccfef3fbfc2cf08fc230fb033
noncomputable def c2802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2802tl c2802tr
noncomputable def c2802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2802t⟩
theorem c2802tl_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tl.values = true := by
  decide +kernel
theorem c2802tr_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tr.values = true := by
  decide +kernel
theorem c2802t_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2802tl c2802tr (by decide +kernel) c2802tl_closed c2802tr_closed
noncomputable def c2802 : VerifiedNonhalting4 := ⟨c2802M,
  GhostNGram.check_neverHalts c2802M c2802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2802t_closed)⟩
noncomputable def c2803M : Machine 4 := unpackMachine4 16679175237
noncomputable def c2803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff30fb3c23f08cfef0f40f1c3c4ccc00c300cf0c43c2
noncomputable def c2803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2803t⟩
theorem c2803t_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803t.values = true := by
  decide +kernel
noncomputable def c2803 : VerifiedNonhalting4 := ⟨c2803M,
  GhostNGram.check_neverHalts c2803M c2803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2803t_closed)⟩
noncomputable def c2804M : Machine 4 := unpackMachine4 16679175257
noncomputable def c2804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303df0f7c3103c43f13fc0ccc00c0cf00fc0fcc
noncomputable def c2804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfe3ff80fffff43c2f3f43fdcff4c3e
noncomputable def c2804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2804tl c2804tr
noncomputable def c2804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2804t⟩
theorem c2804tl_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tl.values = true := by
  decide +kernel
theorem c2804tr_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tr.values = true := by
  decide +kernel
theorem c2804t_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2804tl c2804tr (by decide +kernel) c2804tl_closed c2804tr_closed
noncomputable def c2804 : VerifiedNonhalting4 := ⟨c2804M,
  GhostNGram.check_neverHalts c2804M c2804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2804t_closed)⟩
noncomputable def c2805M : Machine 4 := unpackMachine4 16679175277
noncomputable def c2805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f40f1c3c4c3d3330c3100c00ccc333c31
noncomputable def c2805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff0fe33f80ffc0f8c3ecf08fc200f80fe
noncomputable def c2805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2805tl c2805tr
noncomputable def c2805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2805t⟩
theorem c2805tl_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805tl.values = true := by
  decide +kernel
theorem c2805tr_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805tr.values = true := by
  decide +kernel
theorem c2805t_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2805tl c2805tr (by decide +kernel) c2805tl_closed c2805tr_closed
noncomputable def c2805 : VerifiedNonhalting4 := ⟨c2805M,
  GhostNGram.check_neverHalts c2805M c2805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2805t_closed)⟩
noncomputable def c2806M : Machine 4 := unpackMachine4 16679175337
noncomputable def c2806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f40f1f3c7ff13f33c3100c030c3333f31
noncomputable def c2806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f8ffe03fcc3ef3f7ffd0f08f3e
noncomputable def c2806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2806tl c2806tr
noncomputable def c2806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2806t⟩
theorem c2806tl_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806tl.values = true := by
  decide +kernel
theorem c2806tr_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806tr.values = true := by
  decide +kernel
theorem c2806t_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2806tl c2806tr (by decide +kernel) c2806tl_closed c2806tr_closed
noncomputable def c2806 : VerifiedNonhalting4 := ⟨c2806M,
  GhostNGram.check_neverHalts c2806M c2806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2806t_closed)⟩
noncomputable def c2807M : Machine 4 := unpackMachine4 16679175357
noncomputable def c2807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff1f0f40f1f3c43f13f33c3100c00f03333f31
noncomputable def c2807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfe3ff80ff0f08c3efcf7cfdfff4f3e
noncomputable def c2807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2807tl c2807tr
noncomputable def c2807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2807t⟩
theorem c2807tl_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807tl.values = true := by
  decide +kernel
theorem c2807tr_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807tr.values = true := by
  decide +kernel
theorem c2807t_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2807tl c2807tr (by decide +kernel) c2807tl_closed c2807tr_closed
noncomputable def c2807 : VerifiedNonhalting4 := ⟨c2807M,
  GhostNGram.check_neverHalts c2807M c2807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2807t_closed)⟩
noncomputable def c2808M : Machine 4 := unpackMachine4 16679175437
noncomputable def c2808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c2808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccfef3f83c2f0f4cfdf3f4c3e
noncomputable def c2808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2808tl c2808tr
noncomputable def c2808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2808t⟩
theorem c2808tl_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808tl.values = true := by
  decide +kernel
theorem c2808tr_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808tr.values = true := by
  decide +kernel
theorem c2808t_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2808tl c2808tr (by decide +kernel) c2808tl_closed c2808tr_closed
noncomputable def c2808 : VerifiedNonhalting4 := ⟨c2808M,
  GhostNGram.check_neverHalts c2808M c2808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2808t_closed)⟩
noncomputable def c2809M : Machine 4 := unpackMachine4 16679175457
noncomputable def c2809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f08c3e33f80f100c0cfcf0c7c3d
noncomputable def c2809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2809t⟩
theorem c2809t_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809t.values = true := by
  decide +kernel
noncomputable def c2809 : VerifiedNonhalting4 := ⟨c2809M,
  GhostNGram.check_neverHalts c2809M c2809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2809t_closed)⟩
noncomputable def c2810M : Machine 4 := unpackMachine4 16679175477
noncomputable def c2810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f80ff30fbc3e33f80f1f0f7cfc00c0cfcf0c43c2
noncomputable def c2810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2810t⟩
theorem c2810t_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810t.values = true := by
  decide +kernel
noncomputable def c2810 : VerifiedNonhalting4 := ⟨c2810M,
  GhostNGram.check_neverHalts c2810M c2810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2810t_closed)⟩
noncomputable def c2811M : Machine 4 := unpackMachine4 16679175537
noncomputable def c2811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7c3103c43fc00c03f033f0ffc
noncomputable def c2811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe03fcc3ef3f7ffd0f08cfe
noncomputable def c2811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2811tl c2811tr
noncomputable def c2811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2811t⟩
theorem c2811tl_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811tl.values = true := by
  decide +kernel
theorem c2811tr_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811tr.values = true := by
  decide +kernel
theorem c2811t_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2811tl c2811tr (by decide +kernel) c2811tl_closed c2811tr_closed
noncomputable def c2811 : VerifiedNonhalting4 := ⟨c2811M,
  GhostNGram.check_neverHalts c2811M c2811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2811t_closed)⟩
noncomputable def c2812M : Machine 4 := unpackMachine4 16679175557
noncomputable def c2812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40f10fc4ffc00c03f033f3c31
noncomputable def c2812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe03fcc3e0ff7ffd0f08cfe
noncomputable def c2812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2812tl c2812tr
noncomputable def c2812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2812t⟩
theorem c2812tl_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812tl.values = true := by
  decide +kernel
theorem c2812tr_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812tr.values = true := by
  decide +kernel
theorem c2812t_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2812tl c2812tr (by decide +kernel) c2812tl_closed c2812tr_closed
noncomputable def c2812 : VerifiedNonhalting4 := ⟨c2812M,
  GhostNGram.check_neverHalts c2812M c2812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2812t_closed)⟩
noncomputable def c2813M : Machine 4 := unpackMachine4 16679175577
noncomputable def c2813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c7c3d33f4ffc00c0cfc0ff3c31
noncomputable def c2813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe03fccfefff43c230f83fe
noncomputable def c2813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2813tl c2813tr
noncomputable def c2813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2813t⟩
theorem c2813tl_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tl.values = true := by
  decide +kernel
theorem c2813tr_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tr.values = true := by
  decide +kernel
theorem c2813t_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2813tl c2813tr (by decide +kernel) c2813tl_closed c2813tr_closed
noncomputable def c2813 : VerifiedNonhalting4 := ⟨c2813M,
  GhostNGram.check_neverHalts c2813M c2813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2813t_closed)⟩
noncomputable def c2814M : Machine 4 := unpackMachine4 16679175597
noncomputable def c2814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3e33f80ff03c7c3d00c0cfcf0c43c2
noncomputable def c2814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2814t⟩
theorem c2814t_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814t.values = true := by
  decide +kernel
noncomputable def c2814 : VerifiedNonhalting4 := ⟨c2814M,
  GhostNGram.check_neverHalts c2814M c2814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2814t_closed)⟩
noncomputable def c2815M : Machine 4 := unpackMachine4 16679183217
noncomputable def c2815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcffe03fcc3efff43c233f83fd33f7cfd0fc4030f0c40f1f0f4ffd
noncomputable def c2815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2815t⟩
theorem c2815t_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815t.values = true := by
  decide +kernel
noncomputable def c2815 : VerifiedNonhalting4 := ⟨c2815M,
  GhostNGram.check_neverHalts c2815M c2815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2815t_closed)⟩
noncomputable def c2816M : Machine 4 := unpackMachine4 16679191217
noncomputable def c2816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e33fbc3d00c3c3103c43c2
noncomputable def c2816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2816t⟩
theorem c2816t_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816t.values = true := by
  decide +kernel
noncomputable def c2816 : VerifiedNonhalting4 := ⟨c2816M,
  GhostNGram.check_neverHalts c2816M c2816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2816t_closed)⟩
noncomputable def c2817M : Machine 4 := unpackMachine4 16679199217
noncomputable def c2817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff33fbcfe03fc3c230f80f100c3c31f0f7c3e
noncomputable def c2817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2817t⟩
theorem c2817t_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817t.values = true := by
  decide +kernel
noncomputable def c2817 : VerifiedNonhalting4 := ⟨c2817M,
  GhostNGram.check_neverHalts c2817M c2817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2817t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part188
