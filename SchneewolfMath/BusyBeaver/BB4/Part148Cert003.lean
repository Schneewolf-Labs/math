import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part148
noncomputable def c507M : Machine 4 := unpackMachine4 169572577
noncomputable def c507tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cffc0c0cf0300f000c3c30fcc3cf0
noncomputable def c507tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3130c7c313cc4fcc3333ccc0f33fcc
noncomputable def c507tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c507tll c507tlr
noncomputable def c507trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd00f433d33f4ff133c7cf10fc7ff1
noncomputable def c507trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30cf8f3efcf8c3efff433200fbc3e
noncomputable def c507tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c507trl c507trr
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c507t⟩
theorem c507tll_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tll.values = true := by
  decide +kernel
theorem c507tlr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tlr.values = true := by
  decide +kernel
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c507tll c507tlr (by decide +kernel) c507tll_closed c507tlr_closed
theorem c507trl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507trl.values = true := by
  decide +kernel
theorem c507trr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507trr.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c507trl c507trr (by decide +kernel) c507trl_closed c507trr_closed
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 233572577
noncomputable def c508tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0cf033cf000c3c30fcc3ff0
noncomputable def c508tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7c313cc7fccf3303cc3f30c31
noncomputable def c508tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c508tll c508tlr
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf3efcfbc3e00f8c3e0cfbffdf3f4ffdffc4cf1f3c4ff133f4332
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c508t⟩
theorem c508tll_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tll.values = true := by
  decide +kernel
theorem c508tlr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tlr.values = true := by
  decide +kernel
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c508tll c508tlr (by decide +kernel) c508tll_closed c508tlr_closed
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 425572577
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c33ff03033f3000c3c300cc3cf0
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c33200f8cfd30c4f3103c4ffd
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 489572577
noncomputable def c510tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf030ff0ffc0c0c33c3cf000c3c30fcc03f0
noncomputable def c510tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331ff30c31f0c43ccfc30cccf330fcc
noncomputable def c510tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c510tll c510tlr
noncomputable def c510trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7ff133f7cfdf3c43f1fcc40f133c4ff1
noncomputable def c510trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30cf8f3efcf8c3efff433200fbc3e
noncomputable def c510tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c510trl c510trr
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c510t⟩
theorem c510tll_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tll.values = true := by
  decide +kernel
theorem c510tlr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tlr.values = true := by
  decide +kernel
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c510tll c510tlr (by decide +kernel) c510tll_closed c510tlr_closed
theorem c510trl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510trl.values = true := by
  decide +kernel
theorem c510trr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510trr.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c510trl c510trr (by decide +kernel) c510trl_closed c510trr_closed
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 553572577
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c33200f8cfd3cc40f13ff43cc3030f0cf3c0030f0c3f30ffc0c31
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 617572577
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc313030f0c0f33cf000c3c30fcc3ff0
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0030c0c33203c4cfd3ff403e
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 745572577
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc33200f8cfd3cc40f13ff43cc3030f0cf3c0030f0c3f30ffc0c31
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 809572577
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c0333cf000c3c30fcc3ff0
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33ff433200f8f3d3cc40f130f4cfd
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 873572577
noncomputable def c515tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0cf033cf000c3c30fcc3ff0
noncomputable def c515tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7c313cc7fccf3303cc3f30c31
noncomputable def c515tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c515tll c515tlr
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccf3efcfbc3e00f8c3e0cfbffdf3f4ffdffc4cf1f3c4ff133f4332
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c515t⟩
theorem c515tll_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tll.values = true := by
  decide +kernel
theorem c515tlr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tlr.values = true := by
  decide +kernel
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c515tll c515tlr (by decide +kernel) c515tll_closed c515tlr_closed
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 1065572577
noncomputable def c516tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cffc0c0cf033cf000c3c30fcc03f0
noncomputable def c516tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4c31f0c4fcc3333ccc0f33fcc
noncomputable def c516tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c516tll c516tlr
noncomputable def c516trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdffc4cfdf3f43f103c4cf1f3c4ff1
noncomputable def c516trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3efcfbc3e0cc803e30f833e
noncomputable def c516tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c516trl c516trr
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c516t⟩
theorem c516tll_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tll.values = true := by
  decide +kernel
theorem c516tlr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tlr.values = true := by
  decide +kernel
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c516tll c516tlr (by decide +kernel) c516tll_closed c516tlr_closed
theorem c516trl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516trl.values = true := by
  decide +kernel
theorem c516trr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516trr.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c516trl c516trr (by decide +kernel) c516trl_closed c516trr_closed
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 1129572577
noncomputable def c517tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c3033c0c3c33cf000c3c30fcc3ff0
noncomputable def c517tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7c313cc7fccf3303cc3f30c31
noncomputable def c517tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c517tll c517tlr
noncomputable def c517trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f4ff133c7cf10fc7ff1
noncomputable def c517trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3efcfbc3e0cc803e30f833e
noncomputable def c517tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c517trl c517trr
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c517t⟩
theorem c517tll_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tll.values = true := by
  decide +kernel
theorem c517tlr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tlr.values = true := by
  decide +kernel
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c517tll c517tlr (by decide +kernel) c517tll_closed c517tlr_closed
theorem c517trl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517trl.values = true := by
  decide +kernel
theorem c517trr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517trr.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c517trl c517trr (by decide +kernel) c517trl_closed c517trr_closed
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 1193572577
noncomputable def c518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc313030f0c0f33cf000c3c30fcc3ff0
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc03e03cc33203c4cfd3ff43f2
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c518t⟩
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 1257572577
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30c0c3c33cf000c3c30fcc3ff0
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc03e03ccffd3cc40f133f4332
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 38548577
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff8cfd00f8c3100c3c3030300f1
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 1318716577
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc4cf1f3c7c31f330c3103c70ccf0300ccc3c0030f0c00f03030ccc
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf3cfbc3e0cfbf3e00f8f02fc0bcfdffc4cfd0c08c3e
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 1318876577
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccfd0c0803e0330c3100c3c3030300f1
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 1319036577
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0f3ccfd0c080c20330c3100c3c3030300f1
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 1319516577
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c33cf000c3c30fcc3ff0
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c30200f8cfd30c4f3103c4ffd
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 1319836577
noncomputable def c525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c0333cf000c3c30fcc3ff0
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c30200f8ffd3cc40f133f4002
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c525t⟩
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tl.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 1320476577
noncomputable def c526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c4c31f0c40f1f0300cc00c3c3030330cc
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc3e0f3cfcffcc803ef3f43323cc8c3e
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c526t⟩
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tl.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 1320636577
noncomputable def c527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3103c4cfd03330cc00c3c303030c31
noncomputable def c527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff0f83cf3f3fcf23ccbf3233c803e
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c527t⟩
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tl.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tr.values = true := by
  decide +kernel
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 1321116577
noncomputable def c528tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0c0330c0cf030f0c03c3cf000c3c30fcc3ff0
noncomputable def c528tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc4c31f0c4f31cf30fcc3333ccc0f33fcc
noncomputable def c528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c528tll c528tlr
noncomputable def c528trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbcfd3ff7ffd3fc7ff133c7cf10fc4cfd
noncomputable def c528trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3ff3e0f3cfcff0f833efcc803e30f8f3e
noncomputable def c528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c528trl c528trr
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c528t⟩
theorem c528tll_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tll.values = true := by
  decide +kernel
theorem c528tlr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tlr.values = true := by
  decide +kernel
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c528tll c528tlr (by decide +kernel) c528tll_closed c528tlr_closed
theorem c528trl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528trl.values = true := by
  decide +kernel
theorem c528trr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528trr.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c528trl c528trr (by decide +kernel) c528trl_closed c528trr_closed
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 1321276577
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c33cf000c3c30fcc3ff0
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c33200f8cfd30c4f3103c4ffd
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 1321436577
noncomputable def c530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c0333cf000c3c30fcc3ff0
noncomputable def c530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03c83f200f8ffd3cc40f133f4332
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c530t⟩
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 1) c530tl.values = true := by
  decide +kernel
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 1) c530tr.values = true := by
  decide +kernel
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 2982556577
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31ffc0c0c3c33f3000c3c300cc3cf0
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c03e0f0c3fd03c40fd33f4ffd
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 3622556577
noncomputable def c532tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xd00e3b9346b5a90000030cab5a90000030c0000500e3b30c0000000e3b1800000000000180001a9000001806b5a900000180000050000030c
noncomputable def c532tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x6b6ad00e3b934ad5ad00e3b934002ad00e3b934036ad00e3b934055ad00e3b934035ad00e3b9346b5ad00e3b934ab5ad00e3b9346d5ad00e3b934
noncomputable def c532tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1842555894068) c532tllll c532tlllr
noncomputable def c532tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x2a900071c6c6d5a900003744ad5a900003744001a900071c6c035a900003744056ad00e3b9346d6ad00e3b934ad6ad00e3b934055a900003744
noncomputable def c532tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xd000004990000000003281000001c7632816d6a900071c6c6b6a900071c6cab6a900071c6c056a900071c6cad6a900071c6c
noncomputable def c532tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 60099477838956) c532tllrl c532tllrr
noncomputable def c532tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3015603927628084) c532tlll c532tllr
noncomputable def c532tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x6b5b6000038adab5ad000035a500016000038ad035b6000038ad035ad000035a5ab5ad000004990000d00e3b4990000d000035a56b5ad000035a5
noncomputable def c532tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xab5b500e3b4c9001b500e3b4c9035b500e3b4c96b5b500e3b4c9ad5ad000034b9035ad000034b9055ad000034b96d5ad000034b90001500e3b4c9
noncomputable def c532tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3014543055796397) c532tlrll c532tlrlr
noncomputable def c532tlrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xad6b500e3b4c9ab6b500e3b4c9056b500e3b4c96d6b500e3b4c9036b500e3b4c96d5b500e3b4c9ad5b500e3b4c9002b500e3b4c96b6b500e3b4c9
noncomputable def c532tlrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x66966d6ad000714e1ad6ad000714e1ab6ad000714e1002ad000714e1036ad000714e16b6ad000714e1056ad000714e1
noncomputable def c532tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1842541434081) c532tlrrl c532tlrrr
noncomputable def c532tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 94235892364489) c532tlrl c532tlrr
noncomputable def c532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1888604494234777) c532tll c532tlr
noncomputable def c532trlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x36ad0006e6a6ad5ad000066a6001ad0006e6a6002ad0006e6a6055ad000066a6035ad000066a66b5ad000066a6ab5ad000066a66d5ad000066a6
noncomputable def c532trllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x6b5b500e386a60001500e386a6001b500e386a6035b500e386a6ad6ad0006e6a6ab6ad0006e6a6056ad0006e6a66d6ad0006e6a60000d00e386a6
noncomputable def c532trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1889704006313638) c532trlll c532trllr
noncomputable def c532trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x6d6b500e386a66b6b500e386a6ab6b500e386a6056b500e386a6002b500e386a6055b500e386a66d5b500e386a6ad5b500e386a6036b500e386a6
noncomputable def c532trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x6d5ad1c772ab6ab5ad1c772ab6055ad1c772ab6035ad1c772ab6000001c772ab60000d1c772ab6001ad1c772ab66b5ad1c772ab6
noncomputable def c532trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3050822659442342) c532trlrl c532trlrr
noncomputable def c532trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3014538775725734) c532trll c532trlr
noncomputable def c532trrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x1b51c772ab66d6ad1c772ab6ad6ad1c772ab6000151c772ab6ab6ad1c772ab6002ad1c772ab6036ad1c772ab66b6ad1c772ab6056ad1c772ab6
noncomputable def c532trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xab6b51c772ab6002b51c772ab6036b51c772ab66b6b51c772ab66d5b51c772ab66b5b51c772ab6ab5b51c772ab6055b51c772ab6ad5b51c772ab6
noncomputable def c532trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 59051982924470) c532trrll c532trrlr
noncomputable def c532trrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x6d5ad0006bb376b5ad0006bb37ab5ad0006bb37055ad0006bb37001ad0006bb376d6b51c772ab6ad6b51c772ab6000000006bb37035ad0006bb37
noncomputable def c532trrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xad5ad00071ddb055ad00071ddb6d5ad00071ddb6b5ad00071ddb0000000071ddb001ad00071ddb035ad00071ddbab5ad00071ddb
noncomputable def c532trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3049688773606199) c532trrrl c532trrrr
noncomputable def c532trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 95335866641078) c532trrl c532trrr
noncomputable def c532tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3049689250736822) c532trl c532trr
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 477521558) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 4 5 0xe3b000710000300000), (unpackWindows 31 4 5 0xad6b56d6b5056b5ab6b56b6b5036b5002b5ad5b56d5b5055b5ab5b56b5b5035b5001b500015ad6ad6d6ad056adab6ad6b6ad036ad002adad5ad6d5ad055adab5ad6b5ad035ad001ad0000d00000), c532t⟩
theorem c532tllll_closed : every (GhostNGram.checkLocal c532M c532S 3) c532tllll.values = true := by
  decide +kernel
theorem c532tlllr_closed : every (GhostNGram.checkLocal c532M c532S 3) c532tlllr.values = true := by
  decide +kernel
theorem c532tlll_closed : every (GhostNGram.checkLocal c532M c532S 3) c532tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1842555894068) c532tllll c532tlllr (by decide +kernel) c532tllll_closed c532tlllr_closed
theorem c532tllrl_closed : every (GhostNGram.checkLocal c532M c532S 3) c532tllrl.values = true := by
  decide +kernel
theorem c532tllrr_closed : every (GhostNGram.checkLocal c532M c532S 3) c532tllrr.values = true := by
  decide +kernel
theorem c532tllr_closed : every (GhostNGram.checkLocal c532M c532S 3) c532tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 60099477838956) c532tllrl c532tllrr (by decide +kernel) c532tllrl_closed c532tllrr_closed
theorem c532tll_closed : every (GhostNGram.checkLocal c532M c532S 3) c532tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3015603927628084) c532tlll c532tllr (by decide +kernel) c532tlll_closed c532tllr_closed
theorem c532tlrll_closed : every (GhostNGram.checkLocal c532M c532S 3) c532tlrll.values = true := by
  decide +kernel
theorem c532tlrlr_closed : every (GhostNGram.checkLocal c532M c532S 3) c532tlrlr.values = true := by
  decide +kernel
theorem c532tlrl_closed : every (GhostNGram.checkLocal c532M c532S 3) c532tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3014543055796397) c532tlrll c532tlrlr (by decide +kernel) c532tlrll_closed c532tlrlr_closed
theorem c532tlrrl_closed : every (GhostNGram.checkLocal c532M c532S 3) c532tlrrl.values = true := by
  decide +kernel
theorem c532tlrrr_closed : every (GhostNGram.checkLocal c532M c532S 3) c532tlrrr.values = true := by
  decide +kernel
theorem c532tlrr_closed : every (GhostNGram.checkLocal c532M c532S 3) c532tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1842541434081) c532tlrrl c532tlrrr (by decide +kernel) c532tlrrl_closed c532tlrrr_closed
theorem c532tlr_closed : every (GhostNGram.checkLocal c532M c532S 3) c532tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 94235892364489) c532tlrl c532tlrr (by decide +kernel) c532tlrl_closed c532tlrr_closed
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 3) c532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1888604494234777) c532tll c532tlr (by decide +kernel) c532tll_closed c532tlr_closed
theorem c532trlll_closed : every (GhostNGram.checkLocal c532M c532S 3) c532trlll.values = true := by
  decide +kernel
theorem c532trllr_closed : every (GhostNGram.checkLocal c532M c532S 3) c532trllr.values = true := by
  decide +kernel
theorem c532trll_closed : every (GhostNGram.checkLocal c532M c532S 3) c532trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1889704006313638) c532trlll c532trllr (by decide +kernel) c532trlll_closed c532trllr_closed
theorem c532trlrl_closed : every (GhostNGram.checkLocal c532M c532S 3) c532trlrl.values = true := by
  decide +kernel
theorem c532trlrr_closed : every (GhostNGram.checkLocal c532M c532S 3) c532trlrr.values = true := by
  decide +kernel
theorem c532trlr_closed : every (GhostNGram.checkLocal c532M c532S 3) c532trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3050822659442342) c532trlrl c532trlrr (by decide +kernel) c532trlrl_closed c532trlrr_closed
theorem c532trl_closed : every (GhostNGram.checkLocal c532M c532S 3) c532trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3014538775725734) c532trll c532trlr (by decide +kernel) c532trll_closed c532trlr_closed
theorem c532trrll_closed : every (GhostNGram.checkLocal c532M c532S 3) c532trrll.values = true := by
  decide +kernel
theorem c532trrlr_closed : every (GhostNGram.checkLocal c532M c532S 3) c532trrlr.values = true := by
  decide +kernel
theorem c532trrl_closed : every (GhostNGram.checkLocal c532M c532S 3) c532trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 59051982924470) c532trrll c532trrlr (by decide +kernel) c532trrll_closed c532trrlr_closed
theorem c532trrrl_closed : every (GhostNGram.checkLocal c532M c532S 3) c532trrrl.values = true := by
  decide +kernel
theorem c532trrrr_closed : every (GhostNGram.checkLocal c532M c532S 3) c532trrrr.values = true := by
  decide +kernel
theorem c532trrr_closed : every (GhostNGram.checkLocal c532M c532S 3) c532trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3049688773606199) c532trrrl c532trrrr (by decide +kernel) c532trrrl_closed c532trrrr_closed
theorem c532trr_closed : every (GhostNGram.checkLocal c532M c532S 3) c532trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 95335866641078) c532trrl c532trrr (by decide +kernel) c532trrl_closed c532trrr_closed
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 3) c532tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3049689250736822) c532trl c532trr (by decide +kernel) c532trl_closed c532trr_closed
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 3) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 477521558) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 3878556577
noncomputable def c533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3ccfd00f80fe30c40f100c3c303030c3d
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c533t⟩
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  decide +kernel
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 5222556577
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c03e000c00f30c40f100c3c303030cfd
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 5542556577
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c03e000c00f30c40f100c3c303030cfd
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 6182556577
noncomputable def c536tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31f030cccf3330f000c3c3003c0c0c
noncomputable def c536tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc7cf103c70f133c43f1
noncomputable def c536tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c536tll c536tlr
noncomputable def c536trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf833eccf8c3ef3f403ec0fbc3e
noncomputable def c536trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf00cc00f033c3cf
noncomputable def c536tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c536trl c536trr
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c536t⟩
theorem c536tll_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tll.values = true := by
  decide +kernel
theorem c536tlr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tlr.values = true := by
  decide +kernel
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c536tll c536tlr (by decide +kernel) c536tll_closed c536tlr_closed
theorem c536trl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536trl.values = true := by
  decide +kernel
theorem c536trr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536trr.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c536trl c536trr (by decide +kernel) c536trl_closed c536trr_closed
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 7718556577
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3ff403e03c4c313cc4cfd3033cf0ffc033000c3c30fcc0f0c
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 9382556577
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c30ff0ffc0c0cfcc0cf000c3c300cc3cf0
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3ff403e0f0ccfd0cc4f3103c43fd
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 10022556577
noncomputable def c539tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c33f0cffc0c0cf033cf00fc3f3000c3c3033c0ff0
noncomputable def c539tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c4f31fcc40f130c7c31f330fccff30331
noncomputable def c539tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c539tll c539tlr
noncomputable def c539trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c3e0ff4ffdfff7f3d33f433d3fc7ff13cf7cfd
noncomputable def c539trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf03cc3f30cf8f3efcf80cf
noncomputable def c539tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c539trl c539trr
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c539t⟩
theorem c539tll_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tll.values = true := by
  decide +kernel
theorem c539tlr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tlr.values = true := by
  decide +kernel
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c539tll c539tlr (by decide +kernel) c539tll_closed c539tlr_closed
theorem c539trl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539trl.values = true := by
  decide +kernel
theorem c539trr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539trr.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c539trl c539trr (by decide +kernel) c539trl_closed c539trr_closed
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 10278716577
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf103c4cf130c4fccff33c313330c0cf0300f000c3c300fc3ccc
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcffcf833e3cf83cf30f830200f8cfd3fc7ff1f3f7c3e
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 10278876577
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c43f103c4c31f0c4cf13f30cccf330c0c00c3c30f033fcc
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3ff3e0cf8f3e0f3c03e30fbcfdffc4cfd0c0bc3e
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 10279036577
noncomputable def c542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3fe033c03e03083c203f8ffd30f4cfd30c4030f0c0c0c03c4302
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c542t⟩
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  decide +kernel
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 10279516577
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0c0803e33f4f3103c4ffd3c33ff03033f3000c3c30f3c0c31
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 10279836577
noncomputable def c544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c30200f8ffd03c4cfd0008c313030f0cf3c0030f0c3f30ffc0f31
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c544t⟩
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  decide +kernel
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 10280476577
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c4ff1f0c40f133c7cccff30c0c00c3c30f030c31
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf3cfbf3e0f3cc3ef0f833233f7cfd00f833e
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 10280636577
noncomputable def c546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f7c3d33f4ff133c7cf1ffc7c31ff30c31f030030f0c0c0cf3300f1
noncomputable def c546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccff3fbffef33cf3ef0f833e00f833233c8ff230fbf3e
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c546t⟩
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tl.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tr.values = true := by
  decide +kernel
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 10281116577
noncomputable def c547tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cffc0c0cf0300f000c3c30fcc3cf0
noncomputable def c547tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f0c4f31fcc7fcc3333ccc3f30c31
noncomputable def c547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c547tll c547tlr
noncomputable def c547trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332f3f4ffdfff7ff1f3c43f13fc4cfd
noncomputable def c547trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cf3e30fbc3e0cfbf3e
noncomputable def c547tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c547trl c547trr
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c547t⟩
theorem c547tll_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tll.values = true := by
  decide +kernel
theorem c547tlr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tlr.values = true := by
  decide +kernel
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c547tll c547tlr (by decide +kernel) c547tll_closed c547tlr_closed
theorem c547trl_closed : every (GhostNGram.checkLocal c547M c547S 1) c547trl.values = true := by
  decide +kernel
theorem c547trr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547trr.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c547trl c547trr (by decide +kernel) c547trl_closed c547trr_closed
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 10281276577
noncomputable def c548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0cc803e33f4f3103c4ffd3c33ff03033f3000c3c30f3c0c31
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c548t⟩
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  decide +kernel
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 10281436577
noncomputable def c549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4c0c3c33cf000c3c30fcc3ff0
noncomputable def c549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f200f833203c4cfd3ff40f2
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c549t⟩
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tl.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tr.values = true := by
  decide +kernel
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 11622556577
noncomputable def c550tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0c3c303f0ffc0c0cfcc00f000c3c300cc3cf0
noncomputable def c550tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c4f31fcc40f1ff30c313333ccc3f33c31
noncomputable def c550tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c550tll c550tlr
noncomputable def c550trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e3cf803e30fbc3ef3f4ffd3fc7ff133f7ffd
noncomputable def c550trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cf0ffc3c3cf303fc0f000c303003c30f
noncomputable def c550tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c550trl c550trr
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c550t⟩
theorem c550tll_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tll.values = true := by
  decide +kernel
theorem c550tlr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tlr.values = true := by
  decide +kernel
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c550tll c550tlr (by decide +kernel) c550tll_closed c550tlr_closed
theorem c550trl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550trl.values = true := by
  decide +kernel
theorem c550trr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550trr.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c550trl c550trr (by decide +kernel) c550trl_closed c550trr_closed
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 11942556577
noncomputable def c551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf00f830333f4f3103c4ffd3c33ff03033f3000c3c30f3c0c31
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c551t⟩
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  decide +kernel
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 12582556577
noncomputable def c552tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0c3330c0cf030f0c03c3cf000c3c30fcc3ff0
noncomputable def c552tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc40f133c7cf1f0c4f313f33fcc30c7f31
noncomputable def c552tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c552tll c552tlr
noncomputable def c552trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3efcf8c3ef0f833e3ff7ffdffc4cfdf3f403e
noncomputable def c552trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3ff0f0f3cfcff03c30f0ccc00f303cf0f
noncomputable def c552tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c552trl c552trr
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c552t⟩
theorem c552tll_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tll.values = true := by
  decide +kernel
theorem c552tlr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tlr.values = true := by
  decide +kernel
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c552tll c552tlr (by decide +kernel) c552tll_closed c552tlr_closed
theorem c552trl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552trl.values = true := by
  decide +kernel
theorem c552trr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552trr.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c552trl c552trr (by decide +kernel) c552trl_closed c552trr_closed
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 14118556577
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c4c31f0c40f1f030ccc00c3c303033ccc
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffff3e0ffcffff0f833ef3f403e30f8f3e
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 15398556577
noncomputable def c554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfd00f8c3100c3c3030300f1
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c554t⟩
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  decide +kernel
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 16678556577
noncomputable def c555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c7c3d33f4c3100c3c303033c31
noncomputable def c555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0f8cfef3fbcff
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c555t⟩
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tl.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tr.values = true := by
  decide +kernel
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 18022556577
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf133f7c3103c4cf13033c0c00c3030f0c0c31
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff00fc3f00f8c3ef0f8cff
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 18342556577
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0c40f133f7c0c00c3c303030c31
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f30fbc3ef00ccff
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 18470556577
noncomputable def c558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e03c4cfdf3f4c3100c3c303033c31
noncomputable def c558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0fbc03f0ffcff
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c558t⟩
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  decide +kernel
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 18982556577
noncomputable def c559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f4cf1f0c40f1f3c4cccf330c0c00c3c30f030c31
noncomputable def c559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffff3ef0cc33e30fbc3e3cfbc3f
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c559t⟩
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  decide +kernel
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 19110556577
noncomputable def c560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ef0f4cfdf3f4c3100c3c3030300f1
noncomputable def c560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3fbc33f0ffcff
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c560t⟩
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  decide +kernel
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part148
