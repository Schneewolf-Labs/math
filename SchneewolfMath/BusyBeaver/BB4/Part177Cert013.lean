import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part177
noncomputable def c1659M : Machine 4 := unpackMachine4 9260165397
noncomputable def c1659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf3203c4c32f0c8fcc00c4ccc00c00cc0f30331
noncomputable def c1659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf0f0c00f0c3cf3e0c0fff2f3c8ff230f80c3
noncomputable def c1659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1659tl c1659tr
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1659t⟩
theorem c1659tl_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tl.values = true := by
  decide +kernel
theorem c1659tr_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tr.values = true := by
  decide +kernel
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1659tl c1659tr (by decide +kernel) c1659tl_closed c1659tr_closed
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 9388165397
noncomputable def c1660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf3e0c0fff2fccbcf230fbc3203c4c323f300300330ccc00c4f32
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1660t⟩
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660t.values = true := by
  decide +kernel
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 9452165397
noncomputable def c1661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf3e0c0fff2fccbcf230fbc3203c4c323f300300330ccc00c4f32
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1661t⟩
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  decide +kernel
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 9580165397
noncomputable def c1662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80f130c8fcc00c00cc3330031
noncomputable def c1662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0030c0cc3efccbcf2ffc8f3e
noncomputable def c1662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1662tl c1662tr
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1662t⟩
theorem c1662tl_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662tl.values = true := by
  decide +kernel
theorem c1662tr_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662tr.values = true := by
  decide +kernel
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1662tl c1662tr (by decide +kernel) c1662tl_closed c1662tr_closed
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 9836165397
noncomputable def c1663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3200c40f130c83cc00c00cc3330fcc
noncomputable def c1663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30f8f3e0cccff2fcc8cf2f3cbff2
noncomputable def c1663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1663tl c1663tr
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1663t⟩
theorem c1663tl_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663tl.values = true := by
  decide +kernel
theorem c1663tr_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663tr.values = true := by
  decide +kernel
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1663tl c1663tr (by decide +kernel) c1663tl_closed c1663tr_closed
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 10092165397
noncomputable def c1664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf3e0ccfff2fccbcf230fbc3203c4c323f300300330ccc00c4f32
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1664t⟩
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664t.values = true := by
  decide +kernel
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 10220165397
noncomputable def c1665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3203c4c32f0c8fcc00c00cc3330031
noncomputable def c1665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0f30fccf3ef3cbff230f8333
noncomputable def c1665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1665tl c1665tr
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1665t⟩
theorem c1665tl_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665tl.values = true := by
  decide +kernel
theorem c1665tr_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665tr.values = true := by
  decide +kernel
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1665tl c1665tr (by decide +kernel) c1665tl_closed c1665tr_closed
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 10348165397
noncomputable def c1666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f32f0c8f3200c80f10fc4c323f30cccf3303f000c00f00333fcc
noncomputable def c1666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c0cffefff830f33f8f3efcf8c3effc803ef0fbcfe
noncomputable def c1666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1666tl c1666tr
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1666t⟩
theorem c1666tl_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666tl.values = true := by
  decide +kernel
theorem c1666tr_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666tr.values = true := by
  decide +kernel
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1666tl c1666tr (by decide +kernel) c1666tl_closed c1666tr_closed
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 10412165397
noncomputable def c1667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf3230c83f100cbc32ff33ccc3f300cc00c00f033300f1
noncomputable def c1667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c0cffefff830f33f8f3efcf8c3effc803ef0fbcfe
noncomputable def c1667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1667tl c1667tr
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1667t⟩
theorem c1667tl_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tl.values = true := by
  decide +kernel
theorem c1667tr_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tr.values = true := by
  decide +kernel
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1667tl c1667tr (by decide +kernel) c1667tl_closed c1667tr_closed
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 10476165397
noncomputable def c1668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c8f32fcc8c320fc4032f0cbfccf330fcc033003003c03f033300f1
noncomputable def c1668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0ffffbcfe3ff8303fcfbc3e3cf803e0fcbff230f8cfe
noncomputable def c1668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1668tl c1668tr
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1668t⟩
theorem c1668tl_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tl.values = true := by
  decide +kernel
theorem c1668tr_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tr.values = true := by
  decide +kernel
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1668tl c1668tr (by decide +kernel) c1668tl_closed c1668tr_closed
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 10540165397
noncomputable def c1669tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4fccff30ccc00c00f00333ccc
noncomputable def c1669tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcbf32f3c833200c8c32f0c8f32
noncomputable def c1669tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1669tll c1669tlr
noncomputable def c1669trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffbcfe3ffbf3e30fbc3e3cf8cfe
noncomputable def c1669trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0f033c30f030c3c3003cf0f
noncomputable def c1669tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1669trl c1669trr
noncomputable def c1669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1669tl c1669tr
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1669t⟩
theorem c1669tll_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tll.values = true := by
  decide +kernel
theorem c1669tlr_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tlr.values = true := by
  decide +kernel
theorem c1669tl_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1669tll c1669tlr (by decide +kernel) c1669tll_closed c1669tlr_closed
theorem c1669trl_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669trl.values = true := by
  decide +kernel
theorem c1669trr_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669trr.values = true := by
  decide +kernel
theorem c1669tr_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1669trl c1669trr (by decide +kernel) c1669trl_closed c1669trr_closed
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1669tl c1669tr (by decide +kernel) c1669tl_closed c1669tr_closed
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 10668165397
noncomputable def c1670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf3230c83f100cbc32ff33ccc3f300cc00c00f033300f1
noncomputable def c1670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c0cffefff830f33f8f3efcf8c3effc803ef0fbcfe
noncomputable def c1670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1670tl c1670tr
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1670t⟩
theorem c1670tl_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tl.values = true := by
  decide +kernel
theorem c1670tr_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tr.values = true := by
  decide +kernel
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1670tl c1670tr (by decide +kernel) c1670tl_closed c1670tr_closed
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 10732165397
noncomputable def c1671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f32f0c8f3200c80f10fc4c32ff33ccc3f300cc00c00f03330031
noncomputable def c1671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c0cffefff830f33f8f3efcf8c3effc803ef0fbcfe
noncomputable def c1671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1671tl c1671tr
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1671t⟩
theorem c1671tl_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tl.values = true := by
  decide +kernel
theorem c1671tr_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tr.values = true := by
  decide +kernel
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1671tl c1671tr (by decide +kernel) c1671tl_closed c1671tr_closed
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 10796165397
noncomputable def c1672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf3230c83f100cbc32ff33ccc3f300cc00c00f033300f1
noncomputable def c1672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c0cffefff830f33f8f3efcf8c3effc803ef0fbcfe
noncomputable def c1672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1672tl c1672tr
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1672t⟩
theorem c1672tl_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tl.values = true := by
  decide +kernel
theorem c1672tr_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tr.values = true := by
  decide +kernel
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1672tl c1672tr (by decide +kernel) c1672tl_closed c1672tr_closed
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 10860165397
noncomputable def c1673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf23ccbf3230c83f100cbc32ff33ccc3f300cc00c00f033300f1
noncomputable def c1673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c0fffe000c30ff3fbf3e33fbc3e00f8c3e3cf8ffe
noncomputable def c1673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1673tl c1673tr
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1673t⟩
theorem c1673tl_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tl.values = true := by
  decide +kernel
theorem c1673tr_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tr.values = true := by
  decide +kernel
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1673tl c1673tr (by decide +kernel) c1673tl_closed c1673tr_closed
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 11052165397
noncomputable def c1674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3230cbc323fc4cf10fc4032ff33ccc3f300cc00c00f033300f1
noncomputable def c1674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0ffffbcfe3ff8333fcfbc3e3cf803ef3cbff230f8cfe
noncomputable def c1674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1674tl c1674tr
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1674t⟩
theorem c1674tl_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tl.values = true := by
  decide +kernel
theorem c1674tr_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tr.values = true := by
  decide +kernel
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1674tl c1674tr (by decide +kernel) c1674tl_closed c1674tr_closed
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 11116165397
noncomputable def c1675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c8f32fcc8c320fc4032f0cbfcc0f30fcc333003003c00ccf3300f1
noncomputable def c1675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0ffffbcfe3ff8333fcfbc3e3cf803e3fcbff230f8cfe
noncomputable def c1675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1675tl c1675tr
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1675t⟩
theorem c1675tl_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tl.values = true := by
  decide +kernel
theorem c1675tr_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tr.values = true := by
  decide +kernel
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1675tl c1675tr (by decide +kernel) c1675tl_closed c1675tr_closed
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 11180165397
noncomputable def c1676tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4fccff30ccc00c00f00333ccc
noncomputable def c1676tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfbcf2ffc8f3200c8c32f0cbf32
noncomputable def c1676tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1676tll c1676tlr
noncomputable def c1676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33c30f3fcfc0f3c3c3333ffbffe33fbc3e3cfbf3ef3f8cf3
noncomputable def c1676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1676tl c1676tr
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1676t⟩
theorem c1676tll_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tll.values = true := by
  decide +kernel
theorem c1676tlr_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tlr.values = true := by
  decide +kernel
theorem c1676tl_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1676tll c1676tlr (by decide +kernel) c1676tll_closed c1676tlr_closed
theorem c1676tr_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tr.values = true := by
  decide +kernel
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1676tl c1676tr (by decide +kernel) c1676tl_closed c1676tr_closed
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 11308165397
noncomputable def c1677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf3230c83f100cbc32ff33ccc3f300cc00c00f033300f1
noncomputable def c1677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0cccffefff830f33f8f3efcf8c3effc803ef0fbcfe
noncomputable def c1677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1677tl c1677tr
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1677t⟩
theorem c1677tl_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677tl.values = true := by
  decide +kernel
theorem c1677tr_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677tr.values = true := by
  decide +kernel
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1677tl c1677tr (by decide +kernel) c1677tl_closed c1677tr_closed
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 11372165397
noncomputable def c1678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf3230c83f100cbc32ff33ccc3f300cc00c00f033300f1
noncomputable def c1678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0cccffefff830f33f8f3efcf8c3effc803ef0fbcfe
noncomputable def c1678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1678tl c1678tr
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1678t⟩
theorem c1678tl_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678tl.values = true := by
  decide +kernel
theorem c1678tr_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678tr.values = true := by
  decide +kernel
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1678tl c1678tr (by decide +kernel) c1678tl_closed c1678tr_closed
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 11436165397
noncomputable def c1679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f32f0c8f3200c80f10fc4c323f30cccf3303f000c00f00333fcc
noncomputable def c1679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0ffffbcfe3ff8333fcfbc3e3cf803ef3cbff230f8cfe
noncomputable def c1679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1679tl c1679tr
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1679t⟩
theorem c1679tl_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tl.values = true := by
  decide +kernel
theorem c1679tr_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tr.values = true := by
  decide +kernel
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1679tl c1679tr (by decide +kernel) c1679tl_closed c1679tr_closed
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 11500165397
noncomputable def c1680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf23ccbf3230c83f100cbc32ff33ccc3f300cc00c00f033300f1
noncomputable def c1680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f03cfffe0ccc3f3f3fbf3e33fbc3e00f8c3e3cf8ffe
noncomputable def c1680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1680tl c1680tr
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1680t⟩
theorem c1680tl_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680tl.values = true := by
  decide +kernel
theorem c1680tr_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680tr.values = true := by
  decide +kernel
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1680tl c1680tr (by decide +kernel) c1680tl_closed c1680tr_closed
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 11756165397
noncomputable def c1681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cbff20cc8032f0cbf3203c4fccff30ccc00c00f0f3303f1
noncomputable def c1681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0ff03c00f303c30ffffbcfe3ffbf3ef0f8f3e33f8003
noncomputable def c1681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1681tl c1681tr
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1681t⟩
theorem c1681tl_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681tl.values = true := by
  decide +kernel
theorem c1681tr_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681tr.values = true := by
  decide +kernel
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1681tl c1681tr (by decide +kernel) c1681tl_closed c1681tr_closed
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 11948165397
noncomputable def c1682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30fffc8c3e3cfbc32fcc8fcc00c0ccc03c7cf2
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1682t⟩
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682t.values = true := by
  decide +kernel
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 12012165397
noncomputable def c1683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80f130c8fcc00c00cc3330031
noncomputable def c1683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0030c0cc3efccbcf2ffc8f3e
noncomputable def c1683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1683tl c1683tr
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1683t⟩
theorem c1683tl_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tl.values = true := by
  decide +kernel
theorem c1683tr_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tr.values = true := by
  decide +kernel
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1683tl c1683tr (by decide +kernel) c1683tl_closed c1683tr_closed
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 12076165397
noncomputable def c1684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc8c3efcc8032f0cbcf203c4fccff30ccc00c00f0f3303f1
noncomputable def c1684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fc0f003cc0f0c3cffefff8cfe3cfbf3ef3f8003
noncomputable def c1684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1684tl c1684tr
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1684t⟩
theorem c1684tl_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684tl.values = true := by
  decide +kernel
theorem c1684tr_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684tr.values = true := by
  decide +kernel
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1684tl c1684tr (by decide +kernel) c1684tl_closed c1684tr_closed
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 12588165397
noncomputable def c1685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff230fbf320fc7c32f3c8fccff30ccc00c00f0f3300f1
noncomputable def c1685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fc0f003cc0f0c3cffefff8cfe3cfbf3ef3f8033
noncomputable def c1685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1685tl c1685tr
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1685t⟩
theorem c1685tl_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685tl.values = true := by
  decide +kernel
theorem c1685tr_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685tr.values = true := by
  decide +kernel
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1685tl c1685tr (by decide +kernel) c1685tl_closed c1685tr_closed
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 12652165397
noncomputable def c1686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc30fffc8c3e3cfbc32fcc8fcc00c0ccc03c7cf2
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1686t⟩
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686t.values = true := by
  decide +kernel
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 12716165397
noncomputable def c1687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc8c3e03cbc32fccbcf203c4fccff30ccc00c03f0f3303f1
noncomputable def c1687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fc0f003cc0f0c3cffefff8cfe3cfbf3ef3f8033
noncomputable def c1687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1687tl c1687tr
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1687t⟩
theorem c1687tl_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tl.values = true := by
  decide +kernel
theorem c1687tr_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tr.values = true := by
  decide +kernel
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1687tl c1687tr (by decide +kernel) c1687tl_closed c1687tr_closed
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 14124189397
noncomputable def c1688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff0c8c3e03f80f100c0cf033303cd
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1688t⟩
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688t.values = true := by
  decide +kernel
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 14124197397
noncomputable def c1689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f03fcc3e0f37c3200fcccc03c4cf000c0c3030300cd
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1689t⟩
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689t.values = true := by
  decide +kernel
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 14124213397
noncomputable def c1690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f30f8f3ef3cbc32fccbff203c4ccc3f30cf000c03303fc03cd
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1690t⟩
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690t.values = true := by
  decide +kernel
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 14124253397
noncomputable def c1691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffc3230f80f100c0cf033303fd
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1691t⟩
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691t.values = true := by
  decide +kernel
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 14124261397
noncomputable def c1692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4ccc00c0cf0f3c3ccc
noncomputable def c1692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffc320ff4ffdfff4c3e
noncomputable def c1692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1692tl c1692tr
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1692t⟩
theorem c1692tl_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tl.values = true := by
  decide +kernel
theorem c1692tr_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tr.values = true := by
  decide +kernel
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1692tl c1692tr (by decide +kernel) c1692tl_closed c1692tr_closed
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 14124269397
noncomputable def c1693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff40f10ff4ccc00c0cf0f3c3ccc
noncomputable def c1693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccfef0c8c3ef0fbcfe
noncomputable def c1693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1693tl c1693tr
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1693t⟩
theorem c1693tl_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693tl.values = true := by
  decide +kernel
theorem c1693tr_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693tr.values = true := by
  decide +kernel
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1693tl c1693tr (by decide +kernel) c1693tl_closed c1693tr_closed
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 14124277397
noncomputable def c1694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff7ccc03c4cfdf3c3c0c00c3c3033c0ccc
noncomputable def c1694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcf3ffcfccff30ffc3ffff7c3230f833f
noncomputable def c1694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1694tl c1694tr
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1694t⟩
theorem c1694tl_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694tl.values = true := by
  decide +kernel
theorem c1694tr_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694tr.values = true := by
  decide +kernel
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1694tl c1694tr (by decide +kernel) c1694tl_closed c1694tr_closed
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 14124301397
noncomputable def c1695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff7ccc03c43f13fc3ff000c0cf0f3c0ccc
noncomputable def c1695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffffe0cfcf3f33fbcfef0c8c3ef0f8ffe
noncomputable def c1695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1695tl c1695tr
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1695t⟩
theorem c1695tl_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tl.values = true := by
  decide +kernel
theorem c1695tr_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tr.values = true := by
  decide +kernel
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1695tl c1695tr (by decide +kernel) c1695tl_closed c1695tr_closed
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 14124309397
noncomputable def c1696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffdf3300f10fc4ff0ffc3cf000c0cf00fc0ccc
noncomputable def c1696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f3ffbffe0cfccfef3f8c3ef0c83f2f0f83fe
noncomputable def c1696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1696tl c1696tr
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1696t⟩
theorem c1696tl_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tl.values = true := by
  decide +kernel
theorem c1696tr_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tr.values = true := by
  decide +kernel
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1696tl c1696tr (by decide +kernel) c1696tl_closed c1696tr_closed
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 15404165397
noncomputable def c1697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30fbc3e0cfccf1f3c7ccc00c0ccc03c7c32
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1697t⟩
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697t.values = true := by
  decide +kernel
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 16876165397
noncomputable def c1698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3cbc3203c43f103c83cc3f30ccc00c03f0f333fcc
noncomputable def c1698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ffff83030cfccfef3f8c3e3fcbff2f0f8ffe
noncomputable def c1698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1698tl c1698tr
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1698t⟩
theorem c1698tl_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698tl.values = true := by
  decide +kernel
theorem c1698tr_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698tr.values = true := by
  decide +kernel
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1698tl c1698tr (by decide +kernel) c1698tl_closed c1698tr_closed
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 17068165397
noncomputable def c1699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cf8303ffcbcf23fc8c3efcc80f1f0c83cc00c0ccc3f30cf2
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1699t⟩
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699t.values = true := by
  decide +kernel
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 17132165397
noncomputable def c1700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3200c40f130c83cc00c00cc3330fcc
noncomputable def c1700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f30f8f3e0c0cff2fcc8cf2f3cbff2
noncomputable def c1700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1700tl c1700tr
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1700t⟩
theorem c1700tl_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700tl.values = true := by
  decide +kernel
theorem c1700tr_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700tr.values = true := by
  decide +kernel
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1700tl c1700tr (by decide +kernel) c1700tl_closed c1700tr_closed
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 17196165397
noncomputable def c1701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf2f0c83f100cbf32ff303cc3f30ccc00c00f0f3300f1
noncomputable def c1701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc3033ffbffe0cfff3e33fbc3effc8c3e3cfbcfe
noncomputable def c1701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1701tl c1701tr
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1701t⟩
theorem c1701tl_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701tl.values = true := by
  decide +kernel
theorem c1701tr_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701tr.values = true := by
  decide +kernel
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1701tl c1701tr (by decide +kernel) c1701tl_closed c1701tr_closed
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 17708165397
noncomputable def c1702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3cbc3203c43f1fcc83cc3f30ccc00c00f0f333fcc
noncomputable def c1702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc3333ffbffe0cfff3e33fbc3effc8c3e3cfbcfe
noncomputable def c1702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1702tl c1702tr
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1702t⟩
theorem c1702tl_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702tl.values = true := by
  decide +kernel
theorem c1702tr_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702tr.values = true := by
  decide +kernel
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1702tl c1702tr (by decide +kernel) c1702tl_closed c1702tr_closed
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 17772165397
noncomputable def c1703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cf8333ffcbcf23fc8c3efcc80f1f0c83cc00c0ccc3f30cf2
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1703t⟩
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703t.values = true := by
  decide +kernel
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 17836165397
noncomputable def c1704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf2fcc83f1f0c80f2ff303cc3f30ccc00c03f0f3300f1
noncomputable def c1704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc3333ffbffe0cfff3e33fbc3effc8c3e3cfbcfe
noncomputable def c1704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1704tl c1704tr
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1704t⟩
theorem c1704tl_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tl.values = true := by
  decide +kernel
theorem c1704tr_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tr.values = true := by
  decide +kernel
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1704tl c1704tr (by decide +kernel) c1704tl_closed c1704tr_closed
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 18348165397
noncomputable def c1705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f330cfc33cfbff230f8003fcc80f1f0c8ccc00c030c3f33cf2
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1705t⟩
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705t.values = true := by
  decide +kernel
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 18476165397
noncomputable def c1706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcbcf23fcbf3200cbc3233c80f13f33fccf33003003c0ccc0f303f1
noncomputable def c1706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcfc3330fcc3ff0fffef3f8ffefcfbc3e0cf8f3e33f8303
noncomputable def c1706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1706tl c1706tr
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1706t⟩
theorem c1706tl_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tl.values = true := by
  decide +kernel
theorem c1706tr_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tr.values = true := by
  decide +kernel
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1706tl c1706tr (by decide +kernel) c1706tl_closed c1706tr_closed
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 18988165397
noncomputable def c1707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc8c3efcc83f1f0cbcf2ff303cc3f30ccc00c00f0f3300f1
noncomputable def c1707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3fffcfcf33fcc33f0cccffefff8cfe3cfbf3ef3f8cf3
noncomputable def c1707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1707tl c1707tr
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1707t⟩
theorem c1707tl_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707tl.values = true := by
  decide +kernel
theorem c1707tr_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707tr.values = true := by
  decide +kernel
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1707tl c1707tr (by decide +kernel) c1707tl_closed c1707tr_closed
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 19116165397
noncomputable def c1708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8c3ef0f80f100c0cccf333c32
noncomputable def c1708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccf30ff8ffefffbcf3
noncomputable def c1708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1708tl c1708tr
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1708t⟩
theorem c1708tl_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708tl.values = true := by
  decide +kernel
theorem c1708tr_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708tr.values = true := by
  decide +kernel
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1708tl c1708tr (by decide +kernel) c1708tl_closed c1708tr_closed
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 20588165397
noncomputable def c1709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f32f3c83f1ff300f1f0c8cccf3303f000c00f00330fcc
noncomputable def c1709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ffff83030cfccfef3f8f3e30fbc3efcf8ffe
noncomputable def c1709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1709tl c1709tr
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1709t⟩
theorem c1709tl_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tl.values = true := by
  decide +kernel
theorem c1709tr_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tr.values = true := by
  decide +kernel
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1709tl c1709tr (by decide +kernel) c1709tl_closed c1709tr_closed
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 20652165397
noncomputable def c1710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccbcf203c43f1f0cbccc3f300cc00c00f03333fcc
noncomputable def c1710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ffff83030cfccfef3f8f3e30fbc3efcf8ffe
noncomputable def c1710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1710tl c1710tr
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1710t⟩
theorem c1710tl_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tl.values = true := by
  decide +kernel
theorem c1710tr_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tr.values = true := by
  decide +kernel
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1710tl c1710tr (by decide +kernel) c1710tl_closed c1710tr_closed
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 20716165397
noncomputable def c1711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cbcf2f0c80f10fc7f323f30cccf3303f000c00f00333fcc
noncomputable def c1711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc3033ffbffe0cfff3e33fbc3effc8c3e3cfbcfe
noncomputable def c1711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1711tl c1711tr
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1711t⟩
theorem c1711tl_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711tl.values = true := by
  decide +kernel
theorem c1711tr_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711tr.values = true := by
  decide +kernel
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1711tl c1711tr (by decide +kernel) c1711tl_closed c1711tr_closed
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 20780165397
noncomputable def c1712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ef3cbff2f0c80f10fc7f323f30cccf3303f000c00f00333fcc
noncomputable def c1712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcfc0ff0cfc3c300fcf3f0c0cffefff8cfe3cfbf3ef3f80c3
noncomputable def c1712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1712tl c1712tr
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1712t⟩
theorem c1712tl_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712tl.values = true := by
  decide +kernel
theorem c1712tr_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712tr.values = true := by
  decide +kernel
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1712tl c1712tr (by decide +kernel) c1712tl_closed c1712tr_closed
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 20908165397
noncomputable def c1713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccbcf203c43f1f0cbccc3f300cc00c00f03333fcc
noncomputable def c1713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ffff83030cfccfef3f8f3e30fbc3efcf8ffe
noncomputable def c1713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1713tl c1713tr
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1713t⟩
theorem c1713tl_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tl.values = true := by
  decide +kernel
theorem c1713tr_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tr.values = true := by
  decide +kernel
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1713tl c1713tr (by decide +kernel) c1713tl_closed c1713tr_closed
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 20972165397
noncomputable def c1714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf3230c80f10fc7c32ff33ccc3f300cc00c00f03330031
noncomputable def c1714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc3033ffbffe0cfff3e33fbc3effc8c3e3cfbcfe
noncomputable def c1714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1714tl c1714tr
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1714t⟩
theorem c1714tl_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tl.values = true := by
  decide +kernel
theorem c1714tr_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tr.values = true := by
  decide +kernel
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1714tl c1714tr (by decide +kernel) c1714tl_closed c1714tr_closed
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 21036165397
noncomputable def c1715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f32f3c803203c43f1f0cbccc3f300cc00c00f03333fcc
noncomputable def c1715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ffff83030cfccfef3f8f3e30fbc3efcf8ffe
noncomputable def c1715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1715tl c1715tr
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1715t⟩
theorem c1715tl_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tl.values = true := by
  decide +kernel
theorem c1715tr_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tr.values = true := by
  decide +kernel
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1715tl c1715tr (by decide +kernel) c1715tl_closed c1715tr_closed
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 21100165397
noncomputable def c1716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2ffcbc3203c43f1fccbccc3f300cc00c00f03333fcc
noncomputable def c1716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f000c3030cffcfe3ffbf3ef0f8f3e33fbffe
noncomputable def c1716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1716tl c1716tr
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1716t⟩
theorem c1716tl_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tl.values = true := by
  decide +kernel
theorem c1716tr_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tr.values = true := by
  decide +kernel
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1716tl c1716tr (by decide +kernel) c1716tl_closed c1716tr_closed
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 21292165397
noncomputable def c1717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c32fcc83f103c4cf13fc7ccc3f300cc00c00f03333fcc
noncomputable def c1717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc3333ffbffe0cfff3e33fbc3effc8c3e3cfbcfe
noncomputable def c1717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1717tl c1717tr
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1717t⟩
theorem c1717tl_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tl.values = true := by
  decide +kernel
theorem c1717tr_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tr.values = true := by
  decide +kernel
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1717tl c1717tr (by decide +kernel) c1717tl_closed c1717tr_closed
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 21356165397
noncomputable def c1718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf2f0c80f10fc7f323f33ccc0f300cc00c00f03333fcc
noncomputable def c1718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc3333ffbffe0cfff3e33fbc3effc8c3e3cfbcfe
noncomputable def c1718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1718tl c1718tr
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1718t⟩
theorem c1718tl_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tl.values = true := by
  decide +kernel
theorem c1718tr_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tr.values = true := by
  decide +kernel
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1718tl c1718tr (by decide +kernel) c1718tl_closed c1718tr_closed
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 21420165397
noncomputable def c1719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3effc8c3efcc83f1f0cbcf2ff33ccc3f300cc00c00f033300f1
noncomputable def c1719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cffc3f0cfff3f33cfffe0ccfcfefcf8cfe3ff8ff3
noncomputable def c1719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1719tl c1719tr
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1719t⟩
theorem c1719tl_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719tl.values = true := by
  decide +kernel
theorem c1719tr_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719tr.values = true := by
  decide +kernel
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1719tl c1719tr (by decide +kernel) c1719tl_closed c1719tr_closed
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 21548165397
noncomputable def c1720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccbcf203c43f1f0cbccc3f300cc00c00f03333fcc
noncomputable def c1720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ffff83330cfccfef3f8f3e30fbc3efcf8ffe
noncomputable def c1720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1720tl c1720tr
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1720t⟩
theorem c1720tl_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tl.values = true := by
  decide +kernel
theorem c1720tr_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tr.values = true := by
  decide +kernel
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1720tl c1720tr (by decide +kernel) c1720tl_closed c1720tr_closed
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 21612165397
noncomputable def c1721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccbcf203c43f1f0cbccc3f300cc00c00f03333fcc
noncomputable def c1721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ffff83330cfccfef3f8f3e30fbc3efcf8ffe
noncomputable def c1721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1721tl c1721tr
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1721t⟩
theorem c1721tl_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721tl.values = true := by
  decide +kernel
theorem c1721tr_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721tr.values = true := by
  decide +kernel
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1721tl c1721tr (by decide +kernel) c1721tl_closed c1721tr_closed
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 21676165397
noncomputable def c1722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3203c83f1ff300f1f0c8cccf3303f000c00f00330fcc
noncomputable def c1722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc3333ffbffe0cfff3e33fbc3effc8c3e3cfbcfe
noncomputable def c1722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1722tl c1722tr
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1722t⟩
theorem c1722tl_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722tl.values = true := by
  decide +kernel
theorem c1722tr_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722tr.values = true := by
  decide +kernel
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1722tl c1722tr (by decide +kernel) c1722tl_closed c1722tr_closed
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 21740165397
noncomputable def c1723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2ffcbc3203c43f1fccbccc3f300cc00c00f03333fcc
noncomputable def c1723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc3f30ccc0f30cffcfe3ffbf3ef0f8f3e33fbffe
noncomputable def c1723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1723tl c1723tr
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1723t⟩
theorem c1723tl_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tl.values = true := by
  decide +kernel
theorem c1723tr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tr.values = true := by
  decide +kernel
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1723tl c1723tr (by decide +kernel) c1723tl_closed c1723tr_closed
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 21804165397
noncomputable def c1724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e0cffcf2ffc8c3e03c7c3200c0ccc3f33f32
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1724t⟩
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724t.values = true := by
  decide +kernel
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 23084165397
noncomputable def c1725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cbcf20fc7c32fcc8fccff30ccc00c03f0f3300f1
noncomputable def c1725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f3ffbffe0cfc0fe33f8f3e30fbc3efcfbcfe
noncomputable def c1725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1725tl c1725tr
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1725t⟩
theorem c1725tl_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tl.values = true := by
  decide +kernel
theorem c1725tr_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tr.values = true := by
  decide +kernel
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1725tl c1725tr (by decide +kernel) c1725tl_closed c1725tr_closed
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 24556165397
noncomputable def c1726tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f130c8fccff300f13333ccc00c03f003303cc
noncomputable def c1726tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8ff2ffc803e33cbcf23ccbf3203c83f2
noncomputable def c1726tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1726tll c1726tlr
noncomputable def c1726trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c3fe3ffbffe03f8cfe0cf8f3efcfbcfe
noncomputable def c1726trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff0f0c33f3cfccff
noncomputable def c1726tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c1726trl c1726trr
noncomputable def c1726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1726tl c1726tr
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1726t⟩
theorem c1726tll_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tll.values = true := by
  decide +kernel
theorem c1726tlr_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tlr.values = true := by
  decide +kernel
theorem c1726tl_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1726tll c1726tlr (by decide +kernel) c1726tll_closed c1726tlr_closed
theorem c1726trl_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726trl.values = true := by
  decide +kernel
theorem c1726trr_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726trr.values = true := by
  decide +kernel
theorem c1726tr_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c1726trl c1726trr (by decide +kernel) c1726trl_closed c1726trr_closed
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1726tl c1726tr (by decide +kernel) c1726tl_closed c1726tr_closed
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 24748165397
noncomputable def c1727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30cfcc3ef3cbff23cf80f1f0c8ccc00c03303f33f32
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1727t⟩
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727t.values = true := by
  decide +kernel
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 24812165397
noncomputable def c1728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c833103c4c320f30fcc00c00cc3330031
noncomputable def c1728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf3e0c0c0c33fcbff2fcc8cf2f3c8c3e
noncomputable def c1728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1728tl c1728tr
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1728t⟩
theorem c1728tl_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728tl.values = true := by
  decide +kernel
theorem c1728tr_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728tr.values = true := by
  decide +kernel
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1728tl c1728tr (by decide +kernel) c1728tl_closed c1728tr_closed
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 24876165397
noncomputable def c1729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf8c3ef0fbcf20ccbf32ffc83f1ff300f1f33003003c0ccc3f33c32
noncomputable def c1729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcff0cfc0c30f0cffe33fbcfefff8f3f
noncomputable def c1729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1729tl c1729tr
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1729t⟩
theorem c1729tl_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tl.values = true := by
  decide +kernel
theorem c1729tr_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tr.values = true := by
  decide +kernel
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1729tl c1729tr (by decide +kernel) c1729tl_closed c1729tr_closed
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 25068165397
noncomputable def c1730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f03cc03f30fbcf2ffc8f3ef0c8fcc03c4f0c00c0c0c3333f32
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1730t⟩
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730t.values = true := by
  decide +kernel
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 25388165397
noncomputable def c1731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3e30fbc3ef3cbc32fccbff203c4fccff30ccc00c03f0f3303f1
noncomputable def c1731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcff0cfc0f30fccffe33fbcfefff8f3f
noncomputable def c1731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1731tl c1731tr
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1731t⟩
theorem c1731tl_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731tl.values = true := by
  decide +kernel
theorem c1731tr_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731tr.values = true := by
  decide +kernel
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1731tl c1731tr (by decide +kernel) c1731tl_closed c1731tr_closed
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
noncomputable def c1732M : Machine 4 := unpackMachine4 25452165397
noncomputable def c1732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ef0f8f3effcbf32f3c8c3e0fc7fcc03c7ccc00c0ccc3f33c32
noncomputable def c1732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3cfc3f30cffffef3f8ffe03cff3f
noncomputable def c1732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1732tl c1732tr
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1732t⟩
theorem c1732tl_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tl.values = true := by
  decide +kernel
theorem c1732tr_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tr.values = true := by
  decide +kernel
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1732tl c1732tr (by decide +kernel) c1732tl_closed c1732tr_closed
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 25516165397
noncomputable def c1733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf8c3ef0f83f2fccbcf2ffc83f1ff300f1f3300300fc0ccc3f33c32
noncomputable def c1733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcff0cfc0f30fccffe33fbcfefff8f3f
noncomputable def c1733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1733tl c1733tr
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1733t⟩
theorem c1733tl_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tl.values = true := by
  decide +kernel
theorem c1733tr_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tr.values = true := by
  decide +kernel
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1733tl c1733tr (by decide +kernel) c1733tl_closed c1733tr_closed
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 1324237437
noncomputable def c1734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7cfc03c43f1c3c3c3c00c3c3003c0cfc
noncomputable def c1734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fcfe0c3cf0f30fbc3e3337ccdf0c8cfe
noncomputable def c1734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1734tl c1734tr
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1734t⟩
theorem c1734tl_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734tl.values = true := by
  decide +kernel
theorem c1734tr_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734tr.values = true := by
  decide +kernel
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1734tl c1734tr (by decide +kernel) c1734tl_closed c1734tr_closed
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 2604237437
noncomputable def c1735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0f30fbccdf0c830fc3c7cfc03c7c3c00c3c3033f0ccd
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1735t⟩
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735t.values = true := by
  decide +kernel
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 10284237437
noncomputable def c1736tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c1736tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0fc4ccdf337ffc33f3cfc3ff00f1
noncomputable def c1736tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1736tll c1736tlr
noncomputable def c1736trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef3cbff200f8f3200c8c32f0cbf32
noncomputable def c1736trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ffff830f3c3fcfe3cfbf3e33f8ffe
noncomputable def c1736tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1736trl c1736trr
noncomputable def c1736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1736tl c1736tr
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1736t⟩
theorem c1736tll_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736tll.values = true := by
  decide +kernel
theorem c1736tlr_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736tlr.values = true := by
  decide +kernel
theorem c1736tl_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1736tll c1736tlr (by decide +kernel) c1736tll_closed c1736tlr_closed
theorem c1736trl_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736trl.values = true := by
  decide +kernel
theorem c1736trr_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736trr.values = true := by
  decide +kernel
theorem c1736tr_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1736trl c1736trr (by decide +kernel) c1736trl_closed c1736trr_closed
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1736tl c1736tr (by decide +kernel) c1736tl_closed c1736tr_closed
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 15404237437
noncomputable def c1737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3ef337c32f0fbcf103c4cf133f0030f0c3c3cf3f0ccd
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1737t⟩
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737t.values = true := by
  decide +kernel
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 16684237437
noncomputable def c1738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c1738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffcf2f337c3233c8c3e
noncomputable def c1738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1738tl c1738tr
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1738t⟩
theorem c1738tl_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tl.values = true := by
  decide +kernel
theorem c1738tr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tr.values = true := by
  decide +kernel
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1738tl c1738tr (by decide +kernel) c1738tl_closed c1738tr_closed
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 20524237437
noncomputable def c1739tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c1739tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f10fc4ffc03f0cfcf3f3ffc
noncomputable def c1739tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1739tll c1739tlr
noncomputable def c1739trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbff230fbf323f37fcdf0cbcf2
noncomputable def c1739trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcffefcf8cfef3fbffe
noncomputable def c1739tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1739trl c1739trr
noncomputable def c1739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1739tl c1739tr
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1739t⟩
theorem c1739tll_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739tll.values = true := by
  decide +kernel
theorem c1739tlr_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739tlr.values = true := by
  decide +kernel
theorem c1739tl_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1739tll c1739tlr (by decide +kernel) c1739tll_closed c1739tlr_closed
theorem c1739trl_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739trl.values = true := by
  decide +kernel
theorem c1739trr_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739trr.values = true := by
  decide +kernel
theorem c1739tr_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1739trl c1739trr (by decide +kernel) c1739trl_closed c1739trr_closed
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1739tl c1739tr (by decide +kernel) c1739tl_closed c1739tr_closed
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 23084237437
noncomputable def c1740tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3ff0f0f3cf000c3c30fcc03f0
noncomputable def c1740tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf3340f1f3f0ffcfff03f1
noncomputable def c1740tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1740tll c1740tlr
noncomputable def c1740trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0fbcf2f0cbf3203cbff2
noncomputable def c1740trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcffe03f8cfef3fbffe
noncomputable def c1740tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1740trl c1740trr
noncomputable def c1740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1740tl c1740tr
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1740t⟩
theorem c1740tll_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tll.values = true := by
  decide +kernel
theorem c1740tlr_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tlr.values = true := by
  decide +kernel
theorem c1740tl_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1740tll c1740tlr (by decide +kernel) c1740tll_closed c1740tlr_closed
theorem c1740trl_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740trl.values = true := by
  decide +kernel
theorem c1740trr_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740trr.values = true := by
  decide +kernel
theorem c1740tr_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1740trl c1740trr (by decide +kernel) c1740trl_closed c1740trr_closed
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1740tl c1740tr (by decide +kernel) c1740tl_closed c1740tr_closed
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 1324317437
noncomputable def c1741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1c3f0cfcf3f3c3c00c3c3030f00fc
noncomputable def c1741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3cc3e33f7cfdf0c83cf
noncomputable def c1741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1741tl c1741tr
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1741t⟩
theorem c1741tl_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tl.values = true := by
  decide +kernel
theorem c1741tr_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tr.values = true := by
  decide +kernel
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1741tl c1741tr (by decide +kernel) c1741tl_closed c1741tr_closed
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 3884317437
noncomputable def c1742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1c3c4cfc00c3c30f0f3cfc
noncomputable def c1742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0fef0c8c3e03f83cf
noncomputable def c1742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1742tl c1742tr
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1742t⟩
theorem c1742tl_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tl.values = true := by
  decide +kernel
theorem c1742tr_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tr.values = true := by
  decide +kernel
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1742tl c1742tr (by decide +kernel) c1742tl_closed c1742tr_closed
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 10284317437
noncomputable def c1743tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfcffc3c3cfcf00f000c3c30fcc3cf0
noncomputable def c1743tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd33f7cfd3ff40f10ff0ffcfff03f1
noncomputable def c1743tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1743tll c1743tlr
noncomputable def c1743trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33effc8c3ef0fbcf20ccbf3233c8ff2
noncomputable def c1743trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cffefcf8cfef3fbffe
noncomputable def c1743tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1743trl c1743trr
noncomputable def c1743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1743tl c1743tr
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1743t⟩
theorem c1743tll_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tll.values = true := by
  decide +kernel
theorem c1743tlr_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tlr.values = true := by
  decide +kernel
theorem c1743tl_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1743tll c1743tlr (by decide +kernel) c1743tll_closed c1743tlr_closed
theorem c1743trl_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743trl.values = true := by
  decide +kernel
theorem c1743trr_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743trr.values = true := by
  decide +kernel
theorem c1743tr_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1743trl c1743trr (by decide +kernel) c1743trl_closed c1743trr_closed
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1743tl c1743tr (by decide +kernel) c1743tl_closed c1743tr_closed
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 14124317437
noncomputable def c1744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffcc3ef3f7c320fffcfc03c7c3c00c3c3033f0cfd
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1744t⟩
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744t.values = true := by
  decide +kernel
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 15404317437
noncomputable def c1745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffcc3ef3f7c320fffcfc03c7c3c00c3c3033f0cfd
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1745t⟩
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745t.values = true := by
  decide +kernel
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 16684317437
noncomputable def c1746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfe30fbc3ef3fbcfd03c4cfd33f0030f0c3c3cf3f3c32
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1746t⟩
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746t.values = true := by
  decide +kernel
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 20524317437
noncomputable def c1747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c1747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83fff0f8cfef3f7c3230fbcfe
noncomputable def c1747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1747tl c1747tr
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1747t⟩
theorem c1747tl_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tl.values = true := by
  decide +kernel
theorem c1747tr_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tr.values = true := by
  decide +kernel
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1747tl c1747tr (by decide +kernel) c1747tl_closed c1747tr_closed
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 23084317437
noncomputable def c1748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdf0c80f10fc4cfdf0f0cfc00c3c300fc3cfc
noncomputable def c1748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcffff3f83fe30fbc3e33f8ffe
noncomputable def c1748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1748tl c1748tr
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1748t⟩
theorem c1748tl_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748tl.values = true := by
  decide +kernel
theorem c1748tr_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748tr.values = true := by
  decide +kernel
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1748tl c1748tr (by decide +kernel) c1748tl_closed c1748tr_closed
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 236197457
noncomputable def c1749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4cfc00c00f0c3c3cfc
noncomputable def c1749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003f0f8cfef3fbc32ffc7c0d00c8c3e
noncomputable def c1749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1749tl c1749tr
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1749t⟩
theorem c1749tl_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tl.values = true := by
  decide +kernel
theorem c1749tr_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tr.values = true := by
  decide +kernel
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1749tl c1749tr (by decide +kernel) c1749tl_closed c1749tr_closed
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 556197457
noncomputable def c1750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ec00fc0d30cbc32f3f00f100c00fc33f0c0d
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1750t⟩
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750t.values = true := by
  decide +kernel
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 7724237457
noncomputable def c1751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff037c3230f8c3100c003c33f00f1
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1751t⟩
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751t.values = true := by
  decide +kernel
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 10284237457
noncomputable def c1752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c43f13034cfc00c00f003f3cfc
noncomputable def c1752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33f800f303cc3e30cbc3200fbc3e
noncomputable def c1752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1752tl c1752tr
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1752t⟩
theorem c1752tl_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tl.values = true := by
  decide +kernel
theorem c1752tr_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tr.values = true := by
  decide +kernel
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1752tl c1752tr (by decide +kernel) c1752tl_closed c1752tr_closed
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 20524237457
noncomputable def c1753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30ffc3ef0c8c3e33f8c0d03c43f133f003003c00fcf3f3c0d
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1753t⟩
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753t.values = true := by
  decide +kernel
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 23084237457
noncomputable def c1754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3e03fbc0d00c0cfc03c7c32
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1754t⟩
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754t.values = true := by
  decide +kernel
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 7724317457
noncomputable def c1755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff0f8ccff0cbcf1f0f4c3e03c4cfcf3f0f3c00c033cfcf0cf1
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1755t⟩
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755t.values = true := by
  decide +kernel
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 10284317457
noncomputable def c1756tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c7cfc00c00f033f03fc
noncomputable def c1756tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbc320cc8ffdfcf4cfdf3f7ffd
noncomputable def c1756tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1756tll c1756tlr
noncomputable def c1756trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf833e3cf8c3ef3c8ff2ffcbc3e
noncomputable def c1756trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccff3f8ffefffbccf
noncomputable def c1756tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1756trl c1756trr
noncomputable def c1756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1756tl c1756tr
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1756t⟩
theorem c1756tll_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tll.values = true := by
  decide +kernel
theorem c1756tlr_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tlr.values = true := by
  decide +kernel
theorem c1756tl_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1756tll c1756tlr (by decide +kernel) c1756tll_closed c1756tlr_closed
theorem c1756trl_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756trl.values = true := by
  decide +kernel
theorem c1756trr_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756trr.values = true := by
  decide +kernel
theorem c1756tr_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1756trl c1756trr (by decide +kernel) c1756trl_closed c1756trr_closed
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1756tl c1756tr (by decide +kernel) c1756tl_closed c1756tr_closed
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 20524317457
noncomputable def c1757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd3ff7c3d03c43f133f43fc3ff0cfc00c03f0f3f3ffc
noncomputable def c1757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffcfe3ffbc3ef0c8c3e33fbffe
noncomputable def c1757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1757tl c1757tr
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1757t⟩
theorem c1757tl_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tl.values = true := by
  decide +kernel
theorem c1757tr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tr.values = true := by
  decide +kernel
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1757tl c1757tr (by decide +kernel) c1757tl_closed c1757tr_closed
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 23084317457
noncomputable def c1758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ff8cfef3f8ffe30fbc3df0cbcfc00c0cfc03c7c3e
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1758t⟩
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758t.values = true := by
  decide +kernel
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 3884173497
noncomputable def c1759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f133f3cfc03c40fc00c0cf0f3c30fc
noncomputable def c1759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc3e303f032cf34fcdff37c32
noncomputable def c1759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1759tl c1759tr
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1759t⟩
theorem c1759tl_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tl.values = true := by
  decide +kernel
theorem c1759tr_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tr.values = true := by
  decide +kernel
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1759tl c1759tr (by decide +kernel) c1759tl_closed c1759tr_closed
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 3884253497
noncomputable def c1760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef03f0323ff7ffdf0cbcfc03c7cf000c0cf033f03fd
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1760t⟩
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760t.values = true := by
  decide +kernel
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 3884317497
noncomputable def c1761tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4f0fcfc3f030fc000c0f0f0fc3c330fc
noncomputable def c1761tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f8f032fc0cbf3fd0cff733fd3cff7c032
noncomputable def c1761tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1761tll c1761tlr
noncomputable def c1761tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfff3f3fcf3ff3fcfcfc3f3ccfcf0ff3ff00ff0ff8f00fc0ff830fecc3f803fe30ff80fcf
noncomputable def c1761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1761tl c1761tr
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1761t⟩
theorem c1761tll_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761tll.values = true := by
  decide +kernel
theorem c1761tlr_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761tlr.values = true := by
  decide +kernel
theorem c1761tl_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1761tll c1761tlr (by decide +kernel) c1761tll_closed c1761tlr_closed
theorem c1761tr_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761tr.values = true := by
  decide +kernel
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1761tl c1761tr (by decide +kernel) c1761tl_closed c1761tr_closed
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 5356165497
noncomputable def c1762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4cfc00c00f0c3c3cfc
noncomputable def c1762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33fbcfec00cc3effc4032f0cbc3e
noncomputable def c1762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1762tl c1762tr
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1762t⟩
theorem c1762tl_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tl.values = true := by
  decide +kernel
theorem c1762tr_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tr.values = true := by
  decide +kernel
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1762tl c1762tr (by decide +kernel) c1762tl_closed c1762tr_closed
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 5676165497
noncomputable def c1763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fc3230fb003f3f00f100c00fc33f0c32
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1763t⟩
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763t.values = true := by
  decide +kernel
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 8300165497
noncomputable def c1764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f300fc03003c0f1f0c8c3c00c003c33f0c3e
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1764t⟩
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764t.values = true := by
  decide +kernel
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 8940165497
noncomputable def c1765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff230fbf3203c7c32f3c8f3c33f0c3c00c03300cf0ffc
noncomputable def c1765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccffc3cccf0f3cff3ffcccf3f0cff33f3cfc0f
noncomputable def c1765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1765tl c1765tr
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1765t⟩
theorem c1765tl_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tl.values = true := by
  decide +kernel
theorem c1765tr_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tr.values = true := by
  decide +kernel
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1765tl c1765tr (by decide +kernel) c1765tl_closed c1765tr_closed
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 11756165497
noncomputable def c1766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f33f8c3ef0f800300c80f10fc4cfc00c00f0f3f3c32
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1766t⟩
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766t.values = true := by
  decide +kernel
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 11948165497
noncomputable def c1767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f000c00f303fc3200c0cfc03c4c3e
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1767t⟩
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767t.values = true := by
  decide +kernel
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 12012165497
noncomputable def c1768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30f8003003c0f130c8cfc00c00fc00c7c32
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1768t⟩
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768t.values = true := by
  decide +kernel
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 12076165497
noncomputable def c1769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f33f8c3ef0f800300c80f10fc4cfc00c00f0f3f3c32
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1769t⟩
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769t.values = true := by
  decide +kernel
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 12588165497
noncomputable def c1770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f00cfc3e33f800ff0c80f10fc4cfc00c00f0f3f0c3e
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1770t⟩
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770t.values = true := by
  decide +kernel
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 12652165497
noncomputable def c1771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00cc00f303fc3200c0cfc03c4c3e
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1771t⟩
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771t.values = true := by
  decide +kernel
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 12716165497
noncomputable def c1772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e0fc7c3203cbcfc00c03f033f00f1
noncomputable def c1772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303fffe33fbcfe3ff8033
noncomputable def c1772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1772tl c1772tr
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1772t⟩
theorem c1772tl_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tl.values = true := by
  decide +kernel
theorem c1772tr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tr.values = true := by
  decide +kernel
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1772tl c1772tr (by decide +kernel) c1772tl_closed c1772tr_closed
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 14124221497
noncomputable def c1773tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf0ff3c0f0f03fcc3ff30fc3c3fc303ccc3f030000c0f0303f0c3f330
noncomputable def c1773tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30d0cc3400f1000c40c310303430fc033f3fff0fcfc0fff0003f03cfc
noncomputable def c1773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c1773tll c1773tlr
noncomputable def c1773trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c323f0c830320ff34ffcd3c0c8fccd0cf34f0cd0fc3430cd0f334f3cd
noncomputable def c1773trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3f3fcfc333f0f0fcfc3f3ccfc3c3e0c0fcff323ccc83f320c0f8f03f
noncomputable def c1773tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1773trl c1773trr
noncomputable def c1773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c1773tl c1773tr
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1773t⟩
theorem c1773tll_closed : every (GhostNGram.checkLocal c1773M c1773S 2) c1773tll.values = true := by
  decide +kernel
theorem c1773tlr_closed : every (GhostNGram.checkLocal c1773M c1773S 2) c1773tlr.values = true := by
  decide +kernel
theorem c1773tl_closed : every (GhostNGram.checkLocal c1773M c1773S 2) c1773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c1773tll c1773tlr (by decide +kernel) c1773tll_closed c1773tlr_closed
theorem c1773trl_closed : every (GhostNGram.checkLocal c1773M c1773S 2) c1773trl.values = true := by
  decide +kernel
theorem c1773trr_closed : every (GhostNGram.checkLocal c1773M c1773S 2) c1773trr.values = true := by
  decide +kernel
theorem c1773tr_closed : every (GhostNGram.checkLocal c1773M c1773S 2) c1773tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1773trl c1773trr (by decide +kernel) c1773trl_closed c1773trr_closed
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 2) c1773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c1773tl c1773tr (by decide +kernel) c1773tl_closed c1773tr_closed
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 14124301497
noncomputable def c1774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0fc4cfdf3f7cfc00c3c3033f00f1
noncomputable def c1774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3f8ffefffbc3efff7c3230f8cfe
noncomputable def c1774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1774tl c1774tr
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1774t⟩
theorem c1774tl_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tl.values = true := by
  decide +kernel
theorem c1774tr_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tr.values = true := by
  decide +kernel
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1774tl c1774tr (by decide +kernel) c1774tl_closed c1774tr_closed
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 14124309497
noncomputable def c1775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcffefffbcfef0f8cfe0ffbc3233f7cfdf3f0030f0c0cfc03c4c3e
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1775t⟩
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775t.values = true := by
  decide +kernel
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 14124317497
noncomputable def c1776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3ff0c8c3e0ffc0f133f4cfc00c3c30f3f3cfd
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1776t⟩
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776t.values = true := by
  decide +kernel
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 21804237497
noncomputable def c1777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc8fcdf0c80f100c0cfc3ff0ccd
noncomputable def c1777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3fffc8c3e3cf833f
noncomputable def c1777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1777tl c1777tr
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1777t⟩
theorem c1777tl_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tl.values = true := by
  decide +kernel
theorem c1777tr_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tr.values = true := by
  decide +kernel
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1777tl c1777tr (by decide +kernel) c1777tl_closed c1777tr_closed
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 21804317497
noncomputable def c1778tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f9780115cd000b15deb940005ead281000a0045734b9780115cd7e5e001e79000000032810000000060000280079a42e5e001e790000456d281
noncomputable def c1778tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2822bcb6000abbd72d8002800048e01720045ebb2fc80117ae7e5f7adeb9405480003827e5f15deb94002deb7ae52e5f7adeb972fc8000382
noncomputable def c1778tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 796655057637) c1778tll c1778tlr
noncomputable def c1778trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f97aef5cde2e5f5bd7378b97822bcde7e5e08af378b97aef5cdecbf315ddf5805cdeb77d62e5e0003319f978000cc6017315ddf5b2fcdeb77d6
noncomputable def c1778trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5cd6f5bbfcbf35bd6eff2fc822bbbf0172bbd6eff2fcaef5bbf0166000227f2f9800089f000008ada5c0002ef569700015bd5a5c05c822bbbf
noncomputable def c1778tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2171062934750) c1778trl c1778trr
noncomputable def c1778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762272950) c1778tl c1778tr
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x17ade2bbd6f55dea00441158000), (unpackWindows 6 3 5 0x32fc80b97e5e5cbc0028000), c1778t⟩
theorem c1778tll_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778tll.values = true := by
  decide +kernel
theorem c1778tlr_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778tlr.values = true := by
  decide +kernel
theorem c1778tl_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 796655057637) c1778tll c1778tlr (by decide +kernel) c1778tll_closed c1778tlr_closed
theorem c1778trl_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778trl.values = true := by
  decide +kernel
theorem c1778trr_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778trr.values = true := by
  decide +kernel
theorem c1778tr_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2171062934750) c1778trl c1778trr (by decide +kernel) c1778trl_closed c1778trr_closed
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762272950) c1778tl c1778tr (by decide +kernel) c1778tl_closed c1778tr_closed
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 24748165497
noncomputable def c1779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2f0cbf32f3c8ffc00c033033f00f1
noncomputable def c1779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3f3cf83c3f0fccff
noncomputable def c1779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1779tl c1779tr
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1779t⟩
theorem c1779tl_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tl.values = true := by
  decide +kernel
theorem c1779tr_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tr.values = true := by
  decide +kernel
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1779tl c1779tr (by decide +kernel) c1779tl_closed c1779tr_closed
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 24812165497
noncomputable def c1780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcffff0fcc3e0f0ccff33c80f1f0c83fc00c0cfc0cc4ff2
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1780t⟩
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780t.values = true := by
  decide +kernel
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 24876165497
noncomputable def c1781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc8c3efccbc320ccbcf203c4ffcfff0cfc00c00f0f3f03f1
noncomputable def c1781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fff3f33fc3ff0f0cffefff8cfe3cfbf3ef3fbc3f
noncomputable def c1781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1781tl c1781tr
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1781t⟩
theorem c1781tl_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tl.values = true := by
  decide +kernel
theorem c1781tr_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tr.values = true := by
  decide +kernel
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1781tl c1781tr (by decide +kernel) c1781tl_closed c1781tr_closed
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 25068165497
noncomputable def c1782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffc3230f8ffc00c0cfc03c43f3
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1782t⟩
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782t.values = true := by
  decide +kernel
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 25388165497
noncomputable def c1783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fbc3230fbc3ef3f00f100c03f033f03f1
noncomputable def c1783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3ffbffe0fcccff
noncomputable def c1783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1783tl c1783tr
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1783t⟩
theorem c1783tl_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tl.values = true := by
  decide +kernel
theorem c1783tr_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tr.values = true := by
  decide +kernel
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1783tl c1783tr (by decide +kernel) c1783tl_closed c1783tr_closed
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 25452165497
noncomputable def c1784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef0c8c3ef0f80f100c0cfcf3f03f1
noncomputable def c1784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3ffbffe0fcccff
noncomputable def c1784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1784tl c1784tr
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1784t⟩
theorem c1784tl_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784tl.values = true := by
  decide +kernel
theorem c1784tr_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784tr.values = true := by
  decide +kernel
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1784tl c1784tr (by decide +kernel) c1784tl_closed c1784tr_closed
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 25516165497
noncomputable def c1785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbc320fc8c3ef3f00f100c03f033f03f1
noncomputable def c1785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3ff3f8ffefff8cff
noncomputable def c1785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1785tl c1785tr
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1785t⟩
theorem c1785tl_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tl.values = true := by
  decide +kernel
theorem c1785tr_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tr.values = true := by
  decide +kernel
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1785tl c1785tr (by decide +kernel) c1785tl_closed c1785tr_closed
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 44165537
noncomputable def c1786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffbcfe3ffbc3ef0c8c3e33f80f13ff3ffcf3f00300fc0cfc0ff03f1
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1786t⟩
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786t.values = true := by
  decide +kernel
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 428237557
noncomputable def c1787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf8303f3cbff230f83cdf0c8ffc00c0cfc03c7f32
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1787t⟩
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787t.values = true := by
  decide +kernel
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 620237557
noncomputable def c1788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c0cc3ef3cbff23cf83cdf0c8ffc00c0cfc03c7f32
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1788t⟩
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788t.values = true := by
  decide +kernel
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 748237557
noncomputable def c1789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330f37c3230f8cfc00c0cf03fc00f1
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1789t⟩
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789t.values = true := by
  decide +kernel
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 1132237557
noncomputable def c1790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf8333f3cbff230f83cdf0c8ffc00c0cfc03c7f32
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1790t⟩
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790t.values = true := by
  decide +kernel
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 1260237557
noncomputable def c1791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f33cfbff230f8333fcc83cdf0c8ffc00c0cfc03c7cf2
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1791t⟩
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791t.values = true := by
  decide +kernel
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 172317557
noncomputable def c1792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc3230f80fd00c0cfc03c43fd
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1792t⟩
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792t.values = true := by
  decide +kernel
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 428317557
noncomputable def c1793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0f0fff2fccbcf230f80f10ff4cfc00c03303ff3c32
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1793t⟩
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793t.values = true := by
  decide +kernel
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 620317557
noncomputable def c1794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c3c33cfbff230f8003fcc83fdf0c8ffc00c0cfc03c7cf2
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1794t⟩
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794t.values = true := by
  decide +kernel
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 748317557
noncomputable def c1795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc3230f80f100c0cfc3ff03fd
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1795t⟩
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795t.values = true := by
  decide +kernel
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 1260317557
noncomputable def c1796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f3f0c8c3e03c403033f03fd
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1796t⟩
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796t.values = true := by
  decide +kernel
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 44165577
noncomputable def c1797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffbffe33fbcfe0ffbc3230fbcfc00c0cfc03c7c3e
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1797t⟩
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797t.values = true := by
  decide +kernel
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 1708165597
noncomputable def c1798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3cf83c3ffcbf32f3c8c3e03c43fc3ff00fc00c033033f3c32
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1798t⟩
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798t.values = true := by
  decide +kernel
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 1772165597
noncomputable def c1799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c3cf33c8ff230f833103c4cfc00c00fc0ff3c32
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1799t⟩
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799t.values = true := by
  decide +kernel
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 1836165597
noncomputable def c1800tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff3cfc0ff30fc00c00f003f0cfc
noncomputable def c1800tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233cbc32fff00f10fc4332
noncomputable def c1800tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1800tll c1800tlr
noncomputable def c1800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cfc3fff83c3ff0fcfefcf8cfe0cfbff230fbc3e3cf8ffe
noncomputable def c1800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1800tl c1800tr
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1800t⟩
theorem c1800tll_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800tll.values = true := by
  decide +kernel
theorem c1800tlr_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800tlr.values = true := by
  decide +kernel
theorem c1800tl_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1800tll c1800tlr (by decide +kernel) c1800tll_closed c1800tlr_closed
theorem c1800tr_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800tr.values = true := by
  decide +kernel
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1800tl c1800tr (by decide +kernel) c1800tl_closed c1800tr_closed
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 2348165597
noncomputable def c1801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f1cff0ffcfff0cfcf3f00fc00c03f0c3f03fc
noncomputable def c1801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf3fcfff30f3cffefff8cfe30fbc3ef3f83f3
noncomputable def c1801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1801tl c1801tr
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1801t⟩
theorem c1801tl_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801tl.values = true := by
  decide +kernel
theorem c1801tr_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801tr.values = true := by
  decide +kernel
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1801tl c1801tr (by decide +kernel) c1801tl_closed c1801tr_closed
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 2476165597
noncomputable def c1802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c83f2cff00f10fc4cfcf3f00fc00c03f0c3f03fc
noncomputable def c1802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf3fcfff30f3cffefffbcfef0f8cfe0ff83f3
noncomputable def c1802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1802tl c1802tr
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1802t⟩
theorem c1802tl_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802tl.values = true := by
  decide +kernel
theorem c1802tr_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802tr.values = true := by
  decide +kernel
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1802tl c1802tr (by decide +kernel) c1802tl_closed c1802tr_closed
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 2604213597
noncomputable def c1803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf83cfffcbf32f3c8c3e0f340f10334cfc00c03303ff3c32
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1803t⟩
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803t.values = true := by
  decide +kernel
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 2604253597
noncomputable def c1804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c0fdf0c8c3e33f00f100c0c3030f003d
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1804t⟩
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804t.values = true := by
  decide +kernel
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 2604261597
noncomputable def c1805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcf30fb0fdf0c83cf30f40f1c3c7cfc00c0cfcf0c40fd
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1805t⟩
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805t.values = true := by
  decide +kernel
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
noncomputable def c1806M : Machine 4 := unpackMachine4 2604269597
noncomputable def c1806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cff0c8c3e03c403033f00fd
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1806t⟩
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806t.values = true := by
  decide +kernel
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 2604301597
noncomputable def c1807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4ff1ffc40f100c0cfcf3f03f1
noncomputable def c1807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3ccfef0c8c3ef0fbcfe
noncomputable def c1807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1807tl c1807tr
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1807t⟩
theorem c1807tl_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tl.values = true := by
  decide +kernel
theorem c1807tr_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tr.values = true := by
  decide +kernel
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1807tl c1807tr (by decide +kernel) c1807tl_closed c1807tr_closed
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 3884165597
noncomputable def c1808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cf30f80fe03c403033f3c32
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1808t⟩
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808t.values = true := by
  decide +kernel
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 5356165597
noncomputable def c1809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc40320fc73f13fc7cfc03c70f000c00f033f30f1
noncomputable def c1809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3c003003ccfe30fbc3ef3f80cf
noncomputable def c1809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1809tl c1809tr
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1809t⟩
theorem c1809tl_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tl.values = true := by
  decide +kernel
theorem c1809tr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tr.values = true := by
  decide +kernel
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1809tl c1809tr (by decide +kernel) c1809tl_closed c1809tr_closed
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 5548165597
noncomputable def c1810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf000c00f033fc3200c0cfc03c4c3e
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1810t⟩
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810t.values = true := by
  decide +kernel
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 5612165597
noncomputable def c1811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c833103c43fc00c00fc33f0031
noncomputable def c1811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c00333c8ff230f83c3
noncomputable def c1811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1811tl c1811tr
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1811t⟩
theorem c1811tl_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tl.values = true := by
  decide +kernel
theorem c1811tr_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tr.values = true := by
  decide +kernel
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1811tl c1811tr (by decide +kernel) c1811tl_closed c1811tr_closed
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 5676165597
noncomputable def c1812tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1c03c730fc3c3f3f0fc303c3c0f0000c000f0c03c030fc
noncomputable def c1812tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cbf3f1000cb00320cfc733f1c0fc4c3f1f0fc4f3f1
noncomputable def c1812tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1812tll c1812tlr
noncomputable def c1812trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3000f0033ff0fe0000c000f0c3fb30fe0c0f8f03efc0f8f0fe
noncomputable def c1812trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c33cfccf3cf3cfc0f3cc3cf3033fc0cf00f3fc3cf
noncomputable def c1812tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196815) c1812trl c1812trr
noncomputable def c1812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1812tl c1812tr
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1812t⟩
theorem c1812tll_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tll.values = true := by
  decide +kernel
theorem c1812tlr_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tlr.values = true := by
  decide +kernel
theorem c1812tl_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1812tll c1812tlr (by decide +kernel) c1812tll_closed c1812tlr_closed
theorem c1812trl_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812trl.values = true := by
  decide +kernel
theorem c1812trr_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812trr.values = true := by
  decide +kernel
theorem c1812tr_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196815) c1812trl c1812trr (by decide +kernel) c1812trl_closed c1812trr_closed
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1812tl c1812tr (by decide +kernel) c1812tl_closed c1812tr_closed
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 5932165597
noncomputable def c1813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c033003c0cf03c7c3200c0cfc30c4c3e
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1813t⟩
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813t.values = true := by
  decide +kernel
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 6188165597
noncomputable def c1814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc7c320fc73f13fc7cfc03c70f000c00f033f30f1
noncomputable def c1814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cf00cc00ff0f8cfef3f80cf
noncomputable def c1814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1814tl c1814tr
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1814t⟩
theorem c1814tl_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814tl.values = true := by
  decide +kernel
theorem c1814tr_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814tr.values = true := by
  decide +kernel
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1814tl c1814tr (by decide +kernel) c1814tl_closed c1814tr_closed
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 6252165597
noncomputable def c1815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf00cc00f033fc3200c0cfc03c4c3e
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1815t⟩
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815t.values = true := by
  decide +kernel
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part177
