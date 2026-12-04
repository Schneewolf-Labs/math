import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
noncomputable def c1659M : Machine 4 := unpackMachine4 807147217
noncomputable def c1659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f300f8f02fc0b03e0c08c3df0080c100c0c01c307302
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1659t⟩
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  decide +kernel
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 810347217
noncomputable def c1660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cc03e3c0bf02c0f8302300bc02c30403030040c130f7302
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1660t⟩
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660t.values = true := by
  decide +kernel
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 813547217
noncomputable def c1661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0bc020c0b30203070c100c0c01f004c3d
noncomputable def c1661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330cfc3303cfc3e00fb03e30fb033
noncomputable def c1661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c1661tl c1661tr
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1661t⟩
theorem c1661tl_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tl.values = true := by
  decide +kernel
theorem c1661tr_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tr.values = true := by
  decide +kernel
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c1661tl c1661tr (by decide +kernel) c1661tl_closed c1661tr_closed
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 819947237
noncomputable def c1662tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0304303dcc00703cc0cf3000c130333000c00330f0f0000c030f00003003cc
noncomputable def c1662tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf00f33c3fbc03e0c3fbc033f0c0b030230c08f002c0ff433fd00c08c03e
noncomputable def c1662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1662tl c1662tr
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3c3f0cc00), c1662t⟩
theorem c1662tl_closed : every (GhostNGram.checkLocal c1662M c1662S 2) c1662tl.values = true := by
  decide +kernel
theorem c1662tr_closed : every (GhostNGram.checkLocal c1662M c1662S 2) c1662tr.values = true := by
  decide +kernel
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 2) c1662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1662tl c1662tr (by decide +kernel) c1662tl_closed c1662tr_closed
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 819947257
noncomputable def c1663tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303cc30333c0cc00f3000cc000c030f03c3c300cc
noncomputable def c1663tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f4303d003f4003dcc00400c1c0307003d
noncomputable def c1663tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c1663tll c1663tlr
noncomputable def c1663trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03ec0c08c302f0c08f002c0ff433fd0c0080302
noncomputable def c1663trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03cfc033003ccf0fe0c0fb303e0c3f8c033
noncomputable def c1663tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c1663trl c1663trr
noncomputable def c1663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1663tl c1663tr
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3c3f0cc00), c1663t⟩
theorem c1663tll_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663tll.values = true := by
  decide +kernel
theorem c1663tlr_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663tlr.values = true := by
  decide +kernel
theorem c1663tl_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c1663tll c1663tlr (by decide +kernel) c1663tll_closed c1663tlr_closed
theorem c1663trl_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663trl.values = true := by
  decide +kernel
theorem c1663trr_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663trr.values = true := by
  decide +kernel
theorem c1663tr_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c1663trl c1663trr (by decide +kernel) c1663trl_closed c1663trr_closed
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1663tl c1663tr (by decide +kernel) c1663tl_closed c1663tr_closed
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 819947277
noncomputable def c1664tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf303ff00c33003cc00fc033f0000c030f03c3c00ff0
noncomputable def c1664tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff403fd0cff40ffd03f04303d0ff3330010030430fd
noncomputable def c1664tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c1664tll c1664tlr
noncomputable def c1664trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff8c0fe0c3f8f0fef00f8f03e00c080f02300f800fe
noncomputable def c1664trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcfc033003cc03f333ff83ffe0cff8f3fe03ff8fffe
noncomputable def c1664tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c1664trl c1664trr
noncomputable def c1664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c1664tl c1664tr
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c1664t⟩
theorem c1664tll_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tll.values = true := by
  decide +kernel
theorem c1664tlr_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tlr.values = true := by
  decide +kernel
theorem c1664tl_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c1664tll c1664tlr (by decide +kernel) c1664tll_closed c1664tlr_closed
theorem c1664trl_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664trl.values = true := by
  decide +kernel
theorem c1664trr_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664trr.values = true := by
  decide +kernel
theorem c1664tr_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c1664trl c1664trr (by decide +kernel) c1664trl_closed c1664trr_closed
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c1664tl c1664tr (by decide +kernel) c1664tl_closed c1664tr_closed
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 819947337
noncomputable def c1665tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1174e80d5a0441952df5a06ce0e45d7d681b3854b3a03568110654b35681b380000000000c00000035681b181952c01236c60e45d35681b38
noncomputable def c1665tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x74e45680d599000068cd5a0542ce45680d5990e45d0048db4845d3a3356811152ce11f5a04445d3847d68110000680d5a054
noncomputable def c1665tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 372522056261700) c1665tlll c1665tllr
noncomputable def c1665tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x5a06c4012c62400001005d489000004010000000031004b3910047d6742ce4448cd5991d391123356640065448cd5991d3910047d674
noncomputable def c1665tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x74e44012374d5d3917d681d352ce44012374d5d39135681d3500655681b64b401951236d92d2ce44d5a074d4b3917d681d35
noncomputable def c1665tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1739461757709) c1665tlrl c1665tlrr
noncomputable def c1665tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1740971923044) c1665tll c1665tlr
noncomputable def c1665trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x3106022ce44000475f5d39100011d7d1952c00001808b3911236d97500655f5a02db4b3915a06d97574e45681b65d5d3911236d975
noncomputable def c1665trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x39164012335b8e4597d680d6e19565f5a035b8e45935680d6e391740000484952c60001232645d4800048c98655935680d6e
noncomputable def c1665trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2175862274) c1665trll c1665trlr
noncomputable def c1665trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x54b180000240ce45d11f58e823917400047e38e45d8cd58e821952e03563a08e45d80d58e821952e33563a08654b11f58e82
noncomputable def c1665trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x45d38011f456d174e1233515b54b38011f456d174e5a03515b000180003544c00065a06d51354b39680d456d52ce1233515b
noncomputable def c1665trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 307115931470083) c1665trrl c1665trrr
noncomputable def c1665tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 111432931265902) c1665trl c1665trr
noncomputable def c1665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1740357765997) c1665tl c1665tr
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x1237d680d5a00047d681b11f5a335680d5848cd5a03400040000c0000), (unpackWindows 11 3 6 0xe45d00655175274e44b39145d3952ce1952d52c6000180000), c1665t⟩
theorem c1665tlll_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665tlll.values = true := by
  decide +kernel
theorem c1665tllr_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665tllr.values = true := by
  decide +kernel
theorem c1665tll_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 372522056261700) c1665tlll c1665tllr (by decide +kernel) c1665tlll_closed c1665tllr_closed
theorem c1665tlrl_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665tlrl.values = true := by
  decide +kernel
theorem c1665tlrr_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665tlrr.values = true := by
  decide +kernel
theorem c1665tlr_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1739461757709) c1665tlrl c1665tlrr (by decide +kernel) c1665tlrl_closed c1665tlrr_closed
theorem c1665tl_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1740971923044) c1665tll c1665tlr (by decide +kernel) c1665tll_closed c1665tlr_closed
theorem c1665trll_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665trll.values = true := by
  decide +kernel
theorem c1665trlr_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665trlr.values = true := by
  decide +kernel
theorem c1665trl_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2175862274) c1665trll c1665trlr (by decide +kernel) c1665trll_closed c1665trlr_closed
theorem c1665trrl_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665trrl.values = true := by
  decide +kernel
theorem c1665trrr_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665trrr.values = true := by
  decide +kernel
theorem c1665trr_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 307115931470083) c1665trrl c1665trrr (by decide +kernel) c1665trrl_closed c1665trrr_closed
theorem c1665tr_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 111432931265902) c1665trl c1665trr (by decide +kernel) c1665trl_closed c1665trr_closed
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1740357765997) c1665tl c1665tr (by decide +kernel) c1665tl_closed c1665tr_closed
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 819947377
noncomputable def c1666tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6793359ad019ed8657540004335201599200008040000003201019e0001634067b61782c019f785e0b00003619a9800000000600cf58099a9800017866a60067932d84c
noncomputable def c1666tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc000de4c003433579333d796c2f98cf5c2f0be67acc000120c00365b0cbe000d0bc32f800066a430233d60000c0800000643027acc0013298cf980996d6
noncomputable def c1666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27881739733) c1666tl c1666tr
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xbc32d86404cde176c2f0cd617865b0265a00100018000), (unpackWindows 5 3 5 0xcf33d6f5980030000), c1666t⟩
theorem c1666tl_closed : every (GhostNGram.checkLocal c1666M c1666S 2) c1666tl.values = true := by
  decide +kernel
theorem c1666tr_closed : every (GhostNGram.checkLocal c1666M c1666S 2) c1666tr.values = true := by
  decide +kernel
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 2) c1666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27881739733) c1666tl c1666tr (by decide +kernel) c1666tl_closed c1666tr_closed
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 819947437
noncomputable def c1667tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc10c0f7f3fc0cff0f3fccc007f03c3c3f0f0f0000c3f030fc3c3f0fc
noncomputable def c1667tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00cc00f3fc0f8f0fefc3f8f00200c08f3fdfc3f433fdfcff7c03e
noncomputable def c1667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1667tl c1667tr
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c1667t⟩
theorem c1667tl_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667tl.values = true := by
  decide +kernel
theorem c1667tr_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667tr.values = true := by
  decide +kernel
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1667tl c1667tr (by decide +kernel) c1667tl_closed c1667tr_closed
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 819947457
noncomputable def c1668tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03d3c3f400c1fcff330010c0f7f0fc0cff3f0f0000c0f0f03c3f0f3fc
noncomputable def c1668tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00cc00f3fc0f8f0fefc3fbf00200c0bf3fd0cff4f3fd3c00bc03e
noncomputable def c1668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1668tl c1668tr
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c1668t⟩
theorem c1668tl_closed : every (GhostNGram.checkLocal c1668M c1668S 2) c1668tl.values = true := by
  decide +kernel
theorem c1668tr_closed : every (GhostNGram.checkLocal c1668M c1668S 2) c1668tr.values = true := by
  decide +kernel
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 2) c1668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1668tl c1668tr (by decide +kernel) c1668tl_closed c1668tr_closed
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 819947477
noncomputable def c1669t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c033003cfc03e3c00803023c3f800c10c0f433fc000c0f0f0cc00433fd
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c1669t⟩
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 2) c1669t.values = true := by
  decide +kernel
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 819947537
noncomputable def c1670tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303d0c3f400c10fff3300103f0403fc0cff00ff0000c0f0f00c3f00ffc
noncomputable def c1670tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f303fcfc0333cff8fffe003cfc03e3c0f803020fff4f00203c08f0fe
noncomputable def c1670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1670tl c1670tr
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c1670t⟩
theorem c1670tl_closed : every (GhostNGram.checkLocal c1670M c1670S 2) c1670tl.values = true := by
  decide +kernel
theorem c1670tr_closed : every (GhostNGram.checkLocal c1670M c1670S 2) c1670tr.values = true := by
  decide +kernel
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 2) c1670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1670tl c1670tr (by decide +kernel) c1670tl_closed c1670tr_closed
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 819947557
noncomputable def c1671tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffd00ff433fd0c0f400c103f0430fd0fff033fc03ff030fc000c0f0f000ff33001
noncomputable def c1671tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3003cc03f33fff8f3fe0fffbc0333c3f8f03e0c3f80f023c0080302f00f833fe
noncomputable def c1671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1671tl c1671tr
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c1671t⟩
theorem c1671tl_closed : every (GhostNGram.checkLocal c1671M c1671S 2) c1671tl.values = true := by
  decide +kernel
theorem c1671tr_closed : every (GhostNGram.checkLocal c1671M c1671S 2) c1671tr.values = true := by
  decide +kernel
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 2) c1671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1671tl c1671tr (by decide +kernel) c1671tl_closed c1671tr_closed
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 819947577
noncomputable def c1672tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fd0fff4303d003040fc10c3f433fc0fff00ff0000c0f0f00c3f33001
noncomputable def c1672tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f303fcfc03303ff8fffe003ccf0fe00ffbc03e00c080f023c0f8f3fe
noncomputable def c1672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c1672tl c1672tr
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c1672t⟩
theorem c1672tl_closed : every (GhostNGram.checkLocal c1672M c1672S 2) c1672tl.values = true := by
  decide +kernel
theorem c1672tr_closed : every (GhostNGram.checkLocal c1672M c1672S 2) c1672tr.values = true := by
  decide +kernel
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 2) c1672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c1672tl c1672tr (by decide +kernel) c1672tl_closed c1672tr_closed
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 823147217
noncomputable def c1673t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00cc00f300c0bc03e0ccf8303d033f400c1000c330013c304f002
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c1673t⟩
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673t.values = true := by
  decide +kernel
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 2106347217
noncomputable def c1674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08302cc08f02c304c3d00c0c010307c02
noncomputable def c1674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c0f3c3cc00f00fb03ec308cc2f30b033
noncomputable def c1674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1674tl c1674tr
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1674t⟩
theorem c1674tl_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tl.values = true := by
  decide +kernel
theorem c1674tr_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tr.values = true := by
  decide +kernel
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1674tl c1674tr (by decide +kernel) c1674tl_closed c1674tr_closed
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 829547217
noncomputable def c1675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302f0f7c020c0b0c100c0c010304c3d
noncomputable def c1675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cf033fc0803ec0f80f3
noncomputable def c1675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1675tl c1675tr
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1675t⟩
theorem c1675tl_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tl.values = true := by
  decide +kernel
theorem c1675tr_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tr.values = true := by
  decide +kernel
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1675tl c1675tr (by decide +kernel) c1675tl_closed c1675tr_closed
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 4611955217
noncomputable def c1676tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xe4d6900000201000da002318e09af9a002318e034d6900000201e4d7a0000089001a74000118e000000000001809adcc0000018034d7a000008905f274000118e0
noncomputable def c1676tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x604631c699af9300231c5101a6b00011c695f26b00011c69002d3002315c59aed3002315c5000d30000058d9af930000058db4d6e00003c31000d300231c51
noncomputable def c1676tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 12801) c1676tll c1676tlr
noncomputable def c1676trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x604638d4e05a6b00078e3a5da6b00078e3ab4d6e000006465f26b00004d26000d300238a2e0000000064302000008c638b1a01a6b00004d269af9300238a2e
noncomputable def c1676trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xb4d76046319e35da6b00011747b4d7c000039e300016046319e35f26b00000483000060000399305a6b8c638b725da6b8c638b7201a6b0000048305a6b00011747
noncomputable def c1676tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3181419788733774) c1676trl c1676trr
noncomputable def c1676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3181419788704873) c1676tl c1676tr
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 5 0x463100231000110000300000), (unpackWindows 14 4 5 0xb4d7cb4d76000169af939aed3002d3000d3b4d6e5f26b5da6b05a6b01a6b0000600000), c1676t⟩
theorem c1676tll_closed : every (GhostNGram.checkLocal c1676M c1676S 3) c1676tll.values = true := by
  decide +kernel
theorem c1676tlr_closed : every (GhostNGram.checkLocal c1676M c1676S 3) c1676tlr.values = true := by
  decide +kernel
theorem c1676tl_closed : every (GhostNGram.checkLocal c1676M c1676S 3) c1676tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 12801) c1676tll c1676tlr (by decide +kernel) c1676tll_closed c1676tlr_closed
theorem c1676trl_closed : every (GhostNGram.checkLocal c1676M c1676S 3) c1676trl.values = true := by
  decide +kernel
theorem c1676trr_closed : every (GhostNGram.checkLocal c1676M c1676S 3) c1676trr.values = true := by
  decide +kernel
theorem c1676tr_closed : every (GhostNGram.checkLocal c1676M c1676S 3) c1676tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3181419788733774) c1676trl c1676trr (by decide +kernel) c1676trl_closed c1676trr_closed
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 3) c1676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3181419788704873) c1676tl c1676tr (by decide +kernel) c1676tl_closed c1676tr_closed
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 775155217
noncomputable def c1677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc0230f4002c00bc01030700100c000130070c1
noncomputable def c1677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f300cf033f0cf00e303bf02cc08f02003bc0e
noncomputable def c1677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1677tl c1677tr
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1677t⟩
theorem c1677tl_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677tl.values = true := by
  decide +kernel
theorem c1677tr_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677tr.values = true := by
  decide +kernel
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1677tl c1677tr (by decide +kernel) c1677tl_closed c1677tr_closed
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 778355217
noncomputable def c1678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc08002c00830203070c100c0c01f004c3d
noncomputable def c1678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cfc3303ccc0efc0800ec03bc0e
noncomputable def c1678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1678tl c1678tr
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1678t⟩
theorem c1678tl_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678tl.values = true := by
  decide +kernel
theorem c1678tr_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678tr.values = true := by
  decide +kernel
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1678tl c1678tr (by decide +kernel) c1678tl_closed c1678tr_closed
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 781555217
noncomputable def c1679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0230f4302cc080c100c0c01f0070c1
noncomputable def c1679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c0cfc3303cfc0e003b00e3038033
noncomputable def c1679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c1679tl c1679tr
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1679t⟩
theorem c1679tl_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tl.values = true := by
  decide +kernel
theorem c1679tr_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tr.values = true := by
  decide +kernel
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c1679tl c1679tr (by decide +kernel) c1679tl_closed c1679tr_closed
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 787955237
noncomputable def c1680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc130f40c1f007f01330400c303033000c3030ccc3c0c
noncomputable def c1680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfcf3fc3bc33fccfc0e0c383023cf7f3d3038f0e
noncomputable def c1680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1680tl c1680tr
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1680t⟩
theorem c1680tl_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680tl.values = true := by
  decide +kernel
theorem c1680tr_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680tr.values = true := by
  decide +kernel
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1680tl c1680tr (by decide +kernel) c1680tl_closed c1680tr_closed
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 787955277
noncomputable def c1681tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8ad2000080656880002013465566ab60d19009aad8b464026ab62d19559aad801a3576a4b006881da92c95a2076a4b0068809a92c00000000600000559aa9895a2026a4b2568d5da92c
noncomputable def c1681tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x68d59a5d595a35669754068809a5d501a2cd55926568b35564995a202697562bcb35573101a24d559262bc80007110000cd54804068800058d8af24d55cc65689355649
noncomputable def c1681tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1681tll c1681tlr
noncomputable def c1681trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3464003adaad19000eb6a34640012da8d15eaaed66b457aabb59ad190004b6a3456003b5980036aacd468cadaab351ad158004d260001aa90c08d158004d268cac001351ad15800ed66
noncomputable def c1681trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xd15eaaccebb457aab33acd158004ceb8cac4d562ee32b33558bbb45600133ac0031355893000ccd5624e32b0000893b465aabada8d158000483000c000e24e32b00008bb
noncomputable def c1681tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 900175948650) c1681trl c1681trr
noncomputable def c1681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410370) c1681tl c1681tr
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2acd009a66aa4d57557000ed55800100018000), (unpackWindows 9 3 5 0x4656b46468ca56880d1b45668ac0030000), c1681t⟩
theorem c1681tll_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tll.values = true := by
  decide +kernel
theorem c1681tlr_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tlr.values = true := by
  decide +kernel
theorem c1681tl_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1681tll c1681tlr (by decide +kernel) c1681tll_closed c1681tlr_closed
theorem c1681trl_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681trl.values = true := by
  decide +kernel
theorem c1681trr_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681trr.values = true := by
  decide +kernel
theorem c1681tr_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 900175948650) c1681trl c1681trr (by decide +kernel) c1681trl_closed c1681trr_closed
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410370) c1681tl c1681tr (by decide +kernel) c1681tl_closed c1681tr_closed
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 787955337
noncomputable def c1682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc0f30c08c0ef03bc010304c0c00c000cf030c3d
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1682t⟩
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682t.values = true := by
  decide +kernel
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 787955357
noncomputable def c1683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7c01030403df03000100c000c3030c01
noncomputable def c1683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300ccc33f0ccc0e0008302003bc0e
noncomputable def c1683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1683tl c1683tr
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1683t⟩
theorem c1683tl_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tl.values = true := by
  decide +kernel
theorem c1683tr_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tr.values = true := by
  decide +kernel
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1683tl c1683tr (by decide +kernel) c1683tl_closed c1683tr_closed
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 787955377
noncomputable def c1684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc033f0ccc0e0c0800ef038c3df0040c1f0300300030c0c3004002
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1684t⟩
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684t.values = true := by
  decide +kernel
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 787955457
noncomputable def c1685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc0f33038302003bc0e0304c01f004c3c00c003cf0f0c3d
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1685t⟩
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685t.values = true := by
  decide +kernel
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 787955497
noncomputable def c1686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3303cfc0e0c08c0e30cfc010304c3c00c003cf0f0c3d
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1686t⟩
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686t.values = true := by
  decide +kernel
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 787955577
noncomputable def c1687tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x13c54804068800058dbb6f89e26d22b480002010000000c8062bb81d89b4bb6e07626d006880989ac000000006000006278a9801a389e26b22bbe2789b4
noncomputable def c1687tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x345600130980031313c4601a389e1754000006430200018a90c0aedb81d86cd8aef89e1b36edb80986cdbb6e0001ce62bb80986cd8aee0761b36edbe2786cd
noncomputable def c1687tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3220017514257) c1687tll c1687tlr
noncomputable def c1687trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd3c5624d7768004be36ddb3c4f178d158000483000c000e24db76bb13c5e34573c4f178d15bb13c5e5dda003b179b76800ec5e5ddaec4f179776cf13c5e
noncomputable def c1687trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1776cf13be36ddb3c4ef8d776bb13be36ddaec4ef8cd15cf13be35dda4c4ef8db769313be35dda003af8db76800ebe334564c4ef8cd15bb13be3
noncomputable def c1687tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1887235492835) c1687trl c1687trr
noncomputable def c1687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 888224838) c1687tl c1687tr
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x189e00ec00989e2b3c4dd899313001c00100018000), (unpackWindows 8 3 5 0xbb6f15dc068b6ed5dda68ac0030000), c1687t⟩
theorem c1687tll_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687tll.values = true := by
  decide +kernel
theorem c1687tlr_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687tlr.values = true := by
  decide +kernel
theorem c1687tl_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3220017514257) c1687tll c1687tlr (by decide +kernel) c1687tll_closed c1687tlr_closed
theorem c1687trl_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687trl.values = true := by
  decide +kernel
theorem c1687trr_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687trr.values = true := by
  decide +kernel
theorem c1687tr_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1887235492835) c1687trl c1687trr (by decide +kernel) c1687trl_closed c1687trr_closed
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 888224838) c1687tl c1687tr (by decide +kernel) c1687tl_closed c1687tr_closed
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 791155217
noncomputable def c1688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc0f3303bc0e30ccc3df0f40c100c3c0100f4302
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1688t⟩
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688t.values = true := by
  decide +kernel
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 794355217
noncomputable def c1689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3303cfc0e0038c0e00ccc3d000bc0100c0c010304302
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1689t⟩
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689t.values = true := by
  decide +kernel
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 2077555217
noncomputable def c1690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3df0f4f3df3040c13304c3d3c04c01f00433000c3030ccc3f01
noncomputable def c1690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff3cff3303cc00f00ccf0efc3bc0e0038c0e0c3bc33
noncomputable def c1690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1690tl c1690tr
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1690t⟩
theorem c1690tl_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tl.values = true := by
  decide +kernel
theorem c1690tr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tr.values = true := by
  decide +kernel
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1690tl c1690tr (by decide +kernel) c1690tl_closed c1690tr_closed
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 14877555217
noncomputable def c1691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3d03f7c0100c0c30f0c00c1
noncomputable def c1691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30ffc330c08c0ef0380f3
noncomputable def c1691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1691tl c1691tr
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1691t⟩
theorem c1691tl_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691tl.values = true := by
  decide +kernel
theorem c1691tr_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691tr.values = true := by
  decide +kernel
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1691tl c1691tr (by decide +kernel) c1691tl_closed c1691tr_closed
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 4643955217
noncomputable def c1692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfdc00b0fd30f40fd33f7c010307c3000c0c3030070c1
noncomputable def c1692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c0f300cfc33c3cf03e30fbf02cc08f0200fbc3e
noncomputable def c1692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1692tl c1692tr
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1692t⟩
theorem c1692tl_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tl.values = true := by
  decide +kernel
theorem c1692tr_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tr.values = true := by
  decide +kernel
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1692tl c1692tr (by decide +kernel) c1692tl_closed c1692tr_closed
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 14883955217
noncomputable def c1693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f0ffc3e0c08c3ef0ccc3d33f7c0100c3c300307cfd
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1693t⟩
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693t.values = true := by
  decide +kernel
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 17443955217
noncomputable def c1694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfdf00b0fd30f40fd33f7c010307c3000c0c3030070c1
noncomputable def c1694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc0f3c0cfc33c3cf03e30fbf02cc08f0200fbc3e
noncomputable def c1694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1694tl c1694tr
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1694t⟩
theorem c1694tl_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694tl.values = true := by
  decide +kernel
theorem c1694tr_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694tr.values = true := by
  decide +kernel
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1694tl c1694tr (by decide +kernel) c1694tl_closed c1694tr_closed
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 807155217
noncomputable def c1695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf330fbc3ef0ccc3d00c3c010304302
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1695t⟩
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695t.values = true := by
  decide +kernel
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 810355217
noncomputable def c1696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc08c02f00830203070c100c0c01f004c3d
noncomputable def c1696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c0cfc3303ccc3efc0803ec0fbc3e
noncomputable def c1696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1696tl c1696tr
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1696t⟩
theorem c1696tl_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tl.values = true := by
  decide +kernel
theorem c1696tr_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tr.values = true := by
  decide +kernel
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1696tl c1696tr (by decide +kernel) c1696tl_closed c1696tr_closed
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 813555217
noncomputable def c1697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf330fbc3ef0ccc3d00c3c010304302
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1697t⟩
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697t.values = true := by
  decide +kernel
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 819955237
noncomputable def c1698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc307cccf0040c103330cc00c000cc030ccc
noncomputable def c1698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f0fbc3303cff020c0b3023c08c3e
noncomputable def c1698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1698tl c1698tr
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1698t⟩
theorem c1698tl_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698tl.values = true := by
  decide +kernel
theorem c1698tr_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698tr.values = true := by
  decide +kernel
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1698tl c1698tr (by decide +kernel) c1698tl_closed c1698tr_closed
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 819955257
noncomputable def c1699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f40c1c30403d3333ccc00c00ccc333c01
noncomputable def c1699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccc33f0cc0f3fc08c3e0c0b3023c0bc3e
noncomputable def c1699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1699tl c1699tr
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1699t⟩
theorem c1699tl_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699tl.values = true := by
  decide +kernel
theorem c1699tr_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699tr.values = true := by
  decide +kernel
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1699tl c1699tr (by decide +kernel) c1699tl_closed c1699tr_closed
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 819955337
noncomputable def c1700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc040c1f3300cc3333c013c33c0c0c3000c00c03303033f0c
noncomputable def c1700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f3cfc333cfbf3efccc30230f8f3d30f7c3dfcf7c3e
noncomputable def c1700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1700tl c1700tr
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1700t⟩
theorem c1700tl_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700tl.values = true := by
  decide +kernel
theorem c1700tr_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700tr.values = true := by
  decide +kernel
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1700tl c1700tr (by decide +kernel) c1700tl_closed c1700tr_closed
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 819955357
noncomputable def c1701tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33d0ccf4303d3c0f7f03dfc333f001000c030cc3c33000c1
noncomputable def c1701tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cc00f30c3ccf0f3fc0f8f033fccf403023c0fbf033
noncomputable def c1701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c1701tl c1701tr
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1701t⟩
theorem c1701tl_closed : every (GhostNGram.checkLocal c1701M c1701S 2) c1701tl.values = true := by
  decide +kernel
theorem c1701tr_closed : every (GhostNGram.checkLocal c1701M c1701S 2) c1701tr.values = true := by
  decide +kernel
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 2) c1701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c1701tl c1701tr (by decide +kernel) c1701tl_closed c1701tr_closed
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 819955457
noncomputable def c1702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3303ccc3ef0f4302f0fbc010304cfc00c00fcf3f0c3d
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1702t⟩
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702t.values = true := by
  decide +kernel
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 819955477
noncomputable def c1703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc0f30c08c3ef0fbc010304cfc00c00fcf3f0c3d
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1703t⟩
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703t.values = true := by
  decide +kernel
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 14903155217
noncomputable def c1704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f03ccc3ff0f830230fbc3333f4c3d03f7c0100c3c300307cfd
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1704t⟩
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704t.values = true := by
  decide +kernel
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 768771237
noncomputable def c1705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf330f4302033003000300c1
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1705t⟩
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705t.values = true := by
  decide +kernel
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 768771257
noncomputable def c1706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc30203cc3fd03f4cfd3ff403d03043c1033003003c03f00f30c3d
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1706t⟩
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706t.values = true := by
  decide +kernel
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 771971277
noncomputable def c1707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30c0800e03040300330c3d
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1707t⟩
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707t.values = true := by
  decide +kernel
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 778371277
noncomputable def c1708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc30200380330304c3d00c00cc3004002
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1708t⟩
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708t.values = true := by
  decide +kernel
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 781571277
noncomputable def c1709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c0800e00cc0c100c00cc3004c3d
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1709t⟩
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709t.values = true := by
  decide +kernel
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 803971277
noncomputable def c1710tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330c0c03330cc0fc33f000c0c3033c0ff0
noncomputable def c1710tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73c13f04c3d03070c1cf30fcc30043c1
noncomputable def c1710tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1710tll c1710tlr
noncomputable def c1710trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fb3023c0803e3ff700233f43fdcff4302
noncomputable def c1710trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f30ffb3feccf80fec3f8033
noncomputable def c1710tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1710trl c1710trr
noncomputable def c1710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1710tl c1710tr
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1710t⟩
theorem c1710tll_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tll.values = true := by
  decide +kernel
theorem c1710tlr_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tlr.values = true := by
  decide +kernel
theorem c1710tl_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1710tll c1710tlr (by decide +kernel) c1710tll_closed c1710tlr_closed
theorem c1710trl_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710trl.values = true := by
  decide +kernel
theorem c1710trr_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710trr.values = true := by
  decide +kernel
theorem c1710tr_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1710trl c1710trr (by decide +kernel) c1710trl_closed c1710trr_closed
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1710tl c1710tr (by decide +kernel) c1710tl_closed c1710tr_closed
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 810371277
noncomputable def c1711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cc03ecc08f02c0f8c02c304c3d300403003330cc0304302
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1711t⟩
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711t.values = true := by
  decide +kernel
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 813571277
noncomputable def c1712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc0f330fbc3e30ccc3d0c0bc0100c00cc030403e
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1712t⟩
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712t.values = true := by
  decide +kernel
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 2048771297
noncomputable def c1713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0c080f303040300330c3d
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1713t⟩
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713t.values = true := by
  decide +kernel
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 8448771297
noncomputable def c1714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0c080f303040300330c3d
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1714t⟩
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714t.values = true := by
  decide +kernel
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 14848771297
noncomputable def c1715tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2705e5b96c035a796e5b00d6980796c05c1601e5b0270580796c05c1796e5b000030009b3c000c3ca6cf2705800018000000000601705800018035a600006000033729b3c
noncomputable def c1715tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc804067800048d5c16dcb6192705b72d86435a6dcb61917058f2d8649c163cb61927058003864000d96e5b61705800386435a6000e190d698f2d864
noncomputable def c1715tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805803736) c1715tll c1715tlr
noncomputable def c1715trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6b372dccd00000190c0806b0003ccd019e01e52d4067e5b94b501ac3cb7336d380f2dcad82e0dcb72b6d380003cad0000dcb68660b80003cad82e03cb72b6d38372dcad
noncomputable def c1715trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc3cb5f4c003372d7d3b4e001e56de0b865b95b7b4e196e56dc06b00799a701ad96e669c003000379382e0000163ed38000058f01ac000269e0b800795b7
noncomputable def c1715tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106644226) c1715trl c1715trr
noncomputable def c1715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15915545) c1715tl c1715tr
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x32dc80796e5a3cb40018000), (unpackWindows 8 3 5 0x1ac6b4ed3841709c16b82c0030000), c1715t⟩
theorem c1715tll_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715tll.values = true := by
  decide +kernel
theorem c1715tlr_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715tlr.values = true := by
  decide +kernel
theorem c1715tl_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805803736) c1715tll c1715tlr (by decide +kernel) c1715tll_closed c1715tlr_closed
theorem c1715trl_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715trl.values = true := by
  decide +kernel
theorem c1715trr_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715trr.values = true := by
  decide +kernel
theorem c1715tr_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106644226) c1715trl c1715trr (by decide +kernel) c1715trl_closed c1715trr_closed
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15915545) c1715tl c1715tr (by decide +kernel) c1715tl_closed c1715tr_closed
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 21248771297
noncomputable def c1716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fc0f33ff43020fccc3d03043c1033003003c03f00f30cfd
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1716t⟩
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716t.values = true := by
  decide +kernel
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 22528771297
noncomputable def c1717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0c080f303040300330c3d
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1717t⟩
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717t.values = true := by
  decide +kernel
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 23808771297
noncomputable def c1718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c203ccc3d00c00cc0304302
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1718t⟩
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718t.values = true := by
  decide +kernel
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 25088771297
noncomputable def c1719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0c080f303040300330c3d
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1719t⟩
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719t.values = true := by
  decide +kernel
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 768771337
noncomputable def c1720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3d0c080c100c03300330c3d
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1720t⟩
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720t.values = true := by
  decide +kernel
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 768771377
noncomputable def c1721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc080f303040300330c3d
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1721t⟩
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721t.values = true := by
  decide +kernel
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 768771437
noncomputable def c1722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcfd0c08c3dfff00c133f43fc33f3cfcf0f0030f0c0c3c03f0ffc
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1722t⟩
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722t.values = true := by
  decide +kernel
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 768771457
noncomputable def c1723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc080f3030403003f0c3d
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1723t⟩
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723t.values = true := by
  decide +kernel
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 771971477
noncomputable def c1724tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff00fcc3f03f000c303003c303c
noncomputable def c1724tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f73c130f4cc130040c1c3043c1
noncomputable def c1724tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1724tll c1724tlr
noncomputable def c1724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf0f30fcf0333338fce03cc30ec038c0e3c08c020c0b302003b30e
noncomputable def c1724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1724tl c1724tr
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1724t⟩
theorem c1724tll_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tll.values = true := by
  decide +kernel
theorem c1724tlr_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tlr.values = true := by
  decide +kernel
theorem c1724tl_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1724tll c1724tlr (by decide +kernel) c1724tll_closed c1724tlr_closed
theorem c1724tr_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tr.values = true := by
  decide +kernel
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1724tl c1724tr (by decide +kernel) c1724tl_closed c1724tr_closed
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 778371477
noncomputable def c1725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c304c3d0008c0100c00fcc3f00c1
noncomputable def c1725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303cf00ecc08f020038c0e
noncomputable def c1725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1725tl c1725tr
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1725t⟩
theorem c1725tl_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tl.values = true := by
  decide +kernel
theorem c1725tr_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tr.values = true := by
  decide +kernel
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1725tl c1725tr (by decide +kernel) c1725tl_closed c1725tr_closed
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 781571477
noncomputable def c1726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0b0c130f4c0100c00fcc3f00c1
noncomputable def c1726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc0e3c0800ec038033
noncomputable def c1726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1726tl c1726tr
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1726t⟩
theorem c1726tl_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tl.values = true := by
  decide +kernel
theorem c1726tr_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tr.values = true := by
  decide +kernel
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1726tl c1726tr (by decide +kernel) c1726tl_closed c1726tr_closed
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 803971477
noncomputable def c1727tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fcf3f3c3c3fc3ff003f3cf00fc3c3000c0c3033c33f0
noncomputable def c1727tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f7fc1cf04fc130f40c1c307ffccff0ffc30043c1
noncomputable def c1727tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1727tll c1727tlr
noncomputable def c1727trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e30fbf02cc08f0200fbffdf00b3fdf3f43fd3ff4302
noncomputable def c1727trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3cfcc0f3fffb033c3cccfef3f8f3e0cfb33efcf8ffe
noncomputable def c1727tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1727trl c1727trr
noncomputable def c1727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1727tl c1727tr
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1727t⟩
theorem c1727tll_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tll.values = true := by
  decide +kernel
theorem c1727tlr_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tlr.values = true := by
  decide +kernel
theorem c1727tl_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1727tll c1727tlr (by decide +kernel) c1727tll_closed c1727tlr_closed
theorem c1727trl_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727trl.values = true := by
  decide +kernel
theorem c1727trr_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727trr.values = true := by
  decide +kernel
theorem c1727tr_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1727trl c1727trr (by decide +kernel) c1727trl_closed c1727trr_closed
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1727tl c1727tr (by decide +kernel) c1727tl_closed c1727tr_closed
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 810371477
noncomputable def c1728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02c304c3d3008c0100c00fcc3f00c1
noncomputable def c1728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330fb03303cc03ecc08f02fc0b03e
noncomputable def c1728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1728tl c1728tr
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1728t⟩
theorem c1728tl_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728tl.values = true := by
  decide +kernel
theorem c1728tr_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728tr.values = true := by
  decide +kernel
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1728tl c1728tr (by decide +kernel) c1728tl_closed c1728tr_closed
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 813571477
noncomputable def c1729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc3ef0fbc330304c3d00c00fcf004302
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1729t⟩
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729t.values = true := by
  decide +kernel
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 9728771497
noncomputable def c1730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d0f0403d30f43fc00c00f003f00c1
noncomputable def c1730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333c0f333f4ffd0c083f3
noncomputable def c1730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1730tl c1730tr
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1730t⟩
theorem c1730tl_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tl.values = true := by
  decide +kernel
theorem c1730tr_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tr.values = true := by
  decide +kernel
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1730tl c1730tr (by decide +kernel) c1730tl_closed c1730tr_closed
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 21248771497
noncomputable def c1731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0c080f3030403003f0c3d
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1731t⟩
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731t.values = true := by
  decide +kernel
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
noncomputable def c1732M : Machine 4 := unpackMachine4 22528771497
noncomputable def c1732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f43c130f43fc00c03f003f00c1
noncomputable def c1732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc0f30ff4ffd0c083f3
noncomputable def c1732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1732tl c1732tr
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1732t⟩
theorem c1732tl_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tl.values = true := by
  decide +kernel
theorem c1732tr_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tr.values = true := by
  decide +kernel
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1732tl c1732tr (by decide +kernel) c1732tl_closed c1732tr_closed
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 25088771497
noncomputable def c1733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30fc0f30fcc0ff3ff4c3d33f43fc00c00fc0304302
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1733t⟩
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733t.values = true := by
  decide +kernel
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 768771537
noncomputable def c1734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f333f4ffd0c080c10f040fc00c03f00ff0c3d
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1734t⟩
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734t.values = true := by
  decide +kernel
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 768771557
noncomputable def c1735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcccfd3ff430203043c100c00fc0ff0c3d
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1735t⟩
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735t.values = true := by
  decide +kernel
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 2048771577
noncomputable def c1736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c0c20f080f30304c3d00c003c03f0302
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1736t⟩
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736t.values = true := by
  decide +kernel
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 3328771577
noncomputable def c1737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d03043c100f40fc00c00f00fc03fc
noncomputable def c1737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03cc3f3033c30233f43fd3ff43c2
noncomputable def c1737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1737tl c1737tr
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1737t⟩
theorem c1737tl_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tl.values = true := by
  decide +kernel
theorem c1737tr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tr.values = true := by
  decide +kernel
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1737tl c1737tr (by decide +kernel) c1737tl_closed c1737tr_closed
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 8448771577
noncomputable def c1738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3020f080f30304c3d00c033003f0f3d
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1738t⟩
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738t.values = true := by
  decide +kernel
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 11008771577
noncomputable def c1739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3c203ccc3d00c00fc0304302
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1739t⟩
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739t.values = true := by
  decide +kernel
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 16128771577
noncomputable def c1740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c203ccc3d00c00fc0304302
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1740t⟩
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740t.values = true := by
  decide +kernel
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 21248771577
noncomputable def c1741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fcc0ff0f08ffd0c080f330f40c10f040fc00c03f00ff0cfd
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1741t⟩
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741t.values = true := by
  decide +kernel
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 22528771577
noncomputable def c1742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff03cc3020f083f333f43c130f43fc00c00fc0304ffd
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1742t⟩
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742t.values = true := by
  decide +kernel
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 23808771577
noncomputable def c1743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c203ccc3d00c00fc0304302
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1743t⟩
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743t.values = true := by
  decide +kernel
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 25088771577
noncomputable def c1744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc0f30c083c20fccc3d33f43fc00c00fc0304ffd
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1744t⟩
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744t.values = true := by
  decide +kernel
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 768771597
noncomputable def c1745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccffd0c080f30304c3d00c00fc0ff0cfd
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1745t⟩
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745t.values = true := by
  decide +kernel
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 768779217
noncomputable def c1746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc3fd3ff430230f40fd00c00c10f04cfd
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1746t⟩
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746t.values = true := by
  decide +kernel
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 771987257
noncomputable def c1747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f30c0800e03380c130f400100c000c3004002
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1747t⟩
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747t.values = true := by
  decide +kernel
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 771987277
noncomputable def c1748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc30200380ce0304c3d00c000c3004002
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1748t⟩
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748t.values = true := by
  decide +kernel
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 771987297
noncomputable def c1749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc00e03380330304c3d00c000c3004302
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1749t⟩
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749t.values = true := by
  decide +kernel
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 771987477
noncomputable def c1750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08c3d30080c100c003c30070c1
noncomputable def c1750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc0ce3c0800ec03b0ce
noncomputable def c1750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1750tl c1750tr
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1750t⟩
theorem c1750tl_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tl.values = true := by
  decide +kernel
theorem c1750tr_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tr.values = true := by
  decide +kernel
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1750tl c1750tr (by decide +kernel) c1750tl_closed c1750tr_closed
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 2055187217
noncomputable def c1751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03080ce03ccc3d00c00c100f4302
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1751t⟩
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751t.values = true := by
  decide +kernel
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 778387217
noncomputable def c1752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc00e033803330f400200c0c010304302
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1752t⟩
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752t.values = true := by
  decide +kernel
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 2061587217
noncomputable def c1753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf03380f330f40300304302
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1753t⟩
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753t.values = true := by
  decide +kernel
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 803987337
noncomputable def c1754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30203f80c100c000c3030c3d
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1754t⟩
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754t.values = true := by
  decide +kernel
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 803987437
noncomputable def c1755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccffefff80fef3f43020ff8c3df3f00c1f0f0030f0c0c3c33f0cfd
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1755t⟩
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755t.values = true := by
  decide +kernel
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 803987457
noncomputable def c1756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f7c010304c3df0f0cfc00c3c3030f3cfc
noncomputable def c1756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3fe3ffbffe03f8cfe0c08c3ef0fbcfe
noncomputable def c1756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1756tl c1756tr
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1756t⟩
theorem c1756tl_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tl.values = true := by
  decide +kernel
theorem c1756tr_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tr.values = true := by
  decide +kernel
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1756tl c1756tr (by decide +kernel) c1756tl_closed c1756tr_closed
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 803987537
noncomputable def c1757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3043fc3ff00fc00c03f030f0cfc
noncomputable def c1757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe03cc30230f4cfd3ff40fe
noncomputable def c1757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1757tl c1757tr
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1757t⟩
theorem c1757tl_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tl.values = true := by
  decide +kernel
theorem c1757tr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tr.values = true := by
  decide +kernel
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1757tl c1757tr (by decide +kernel) c1757tl_closed c1757tr_closed
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 803987577
noncomputable def c1758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30c080fe030403030f0c3d
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1758t⟩
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758t.values = true := by
  decide +kernel
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 810387217
noncomputable def c1759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302300bc020c0b0c100c0c010304c3d
noncomputable def c1759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c3fb03303ccc3efc0803ec0f80fe
noncomputable def c1759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1759tl c1759tr
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1759t⟩
theorem c1759tl_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tl.values = true := by
  decide +kernel
theorem c1759tr_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tr.values = true := by
  decide +kernel
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1759tl c1759tr (by decide +kernel) c1759tl_closed c1759tr_closed
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 2093587217
noncomputable def c1760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e30f7c3d0c08cc100c30300307cc1
noncomputable def c1760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cfcf3303fcfefcf80fe33f80f3
noncomputable def c1760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1760tl c1760tr
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1760t⟩
theorem c1760tl_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tl.values = true := by
  decide +kernel
theorem c1760tr_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tr.values = true := by
  decide +kernel
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1760tl c1760tr (by decide +kernel) c1760tl_closed c1760tr_closed
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 2048795237
noncomputable def c1761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0c080f303040300030c3d
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1761t⟩
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761t.values = true := by
  decide +kernel
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 2048795337
noncomputable def c1762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0c080f303040300030c3d
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1762t⟩
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762t.values = true := by
  decide +kernel
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 2048795437
noncomputable def c1763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0fcc0cf0c080fd33f40f30304c3c03f3c3000c0c3000f0c3d
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1763t⟩
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763t.values = true := by
  decide +kernel
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 2048795537
noncomputable def c1764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3f3033c30233f4ffd03cc3c10ff00c100f003003c03f003f0c3d
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1764t⟩
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764t.values = true := by
  decide +kernel
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 2048795557
noncomputable def c1765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0c080f3030403000f0c3d
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1765t⟩
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765t.values = true := by
  decide +kernel
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 2048795577
noncomputable def c1766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03080f3003cc3d00c003c0304302
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1766t⟩
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766t.values = true := by
  decide +kernel
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 2048795597
noncomputable def c1767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0c080f3030403000f0c3d
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1767t⟩
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767t.values = true := by
  decide +kernel
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 3328795217
noncomputable def c1768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0c080f300f40300304c3d
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1768t⟩
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768t.values = true := by
  decide +kernel
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 4611995217
noncomputable def c1769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00380f330f40300304302
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1769t⟩
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769t.values = true := by
  decide +kernel
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 8448795217
noncomputable def c1770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c30203ccc3d00c03300304f3d
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1770t⟩
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770t.values = true := by
  decide +kernel
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 11008795217
noncomputable def c1771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3cc0cf30f40300304302
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1771t⟩
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771t.values = true := by
  decide +kernel
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 14848795337
noncomputable def c1772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc30203cc0c100c000c3030c3d
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1772t⟩
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772t.values = true := by
  decide +kernel
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 14848795357
noncomputable def c1773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc30203cc03d00c0c0c0304c3d
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1773t⟩
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  decide +kernel
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 14848795397
noncomputable def c1774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4fcc0304c3d3fc0c0c00c0c3033c0ccc
noncomputable def c1774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0f30ff4ffd0c083f3
noncomputable def c1774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1774tl c1774tr
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1774t⟩
theorem c1774tl_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tl.values = true := by
  decide +kernel
theorem c1774tr_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tr.values = true := by
  decide +kernel
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1774tl c1774tr (by decide +kernel) c1774tl_closed c1774tr_closed
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 14848795437
noncomputable def c1775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffc0f3f3f430203fcc3df3f00c1f0f0030f0c0c3c33f0cfd
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1775t⟩
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775t.values = true := by
  decide +kernel
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 14848795537
noncomputable def c1776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3043fc3ff00fc00c03f030f0cfc
noncomputable def c1776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc30230f4cfd3ff40f3
noncomputable def c1776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1776tl c1776tr
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1776t⟩
theorem c1776tl_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tl.values = true := by
  decide +kernel
theorem c1776tr_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tr.values = true := by
  decide +kernel
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1776tl c1776tr (by decide +kernel) c1776tl_closed c1776tr_closed
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 14848795557
noncomputable def c1777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fcc0ff0c083fd3ff40f303f40c130f4cfc00c0c3c3ff0cfd
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1777t⟩
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777t.values = true := by
  decide +kernel
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 14848795597
noncomputable def c1778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0c080f3030403030f0c3d
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1778t⟩
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778t.values = true := by
  decide +kernel
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 16128795217
noncomputable def c1779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3cc0ff30f40300304302
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1779t⟩
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779t.values = true := by
  decide +kernel
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 21248795217
noncomputable def c1780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff0c080f30fccc3d33f40c100c03f00f04ffd
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1780t⟩
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780t.values = true := by
  decide +kernel
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 22528795217
noncomputable def c1781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc30203cc3f330f4cfd00c00c10f04ffd
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1781t⟩
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781t.values = true := by
  decide +kernel
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 23808795217
noncomputable def c1782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f080f330f40300304302
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1782t⟩
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782t.values = true := by
  decide +kernel
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 25088795217
noncomputable def c1783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0f30fcc0ff33f4ffd00c00c130f4302
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1783t⟩
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783t.values = true := by
  decide +kernel
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 835843237
noncomputable def c1784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c133073ccc3303cc030400cc0300f000c30300fc00cc
noncomputable def c1784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3cfcc0f33338fcec3ccc0e0c3b302cf043023c0b30e
noncomputable def c1784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1784tl c1784tr
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1784t⟩
theorem c1784tl_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784tl.values = true := by
  decide +kernel
theorem c1784tr_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784tr.values = true := by
  decide +kernel
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1784tl c1784tr (by decide +kernel) c1784tl_closed c1784tr_closed
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 835843257
noncomputable def c1785tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c1c000400c1c030700f0000c0c030003c0c00c
noncomputable def c1785tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c0b300200c08c00200f0703c130f043002
noncomputable def c1785tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c1785tll c1785tlr
noncomputable def c1785trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30e0c038030ec0c383f0203c0b0f0233c0b3f02
noncomputable def c1785trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fcc03f3c0fcc00f3cc33b0033300cf00f3
noncomputable def c1785tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1785trl c1785trr
noncomputable def c1785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49922) c1785tl c1785tr
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1785t⟩
theorem c1785tll_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tll.values = true := by
  decide +kernel
theorem c1785tlr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tlr.values = true := by
  decide +kernel
theorem c1785tl_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c1785tll c1785tlr (by decide +kernel) c1785tll_closed c1785tlr_closed
theorem c1785trl_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785trl.values = true := by
  decide +kernel
theorem c1785trr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785trr.values = true := by
  decide +kernel
theorem c1785tr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1785trl c1785trr (by decide +kernel) c1785trl_closed c1785trr_closed
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49922) c1785tl c1785tr (by decide +kernel) c1785tl_closed c1785tr_closed
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 835843277
noncomputable def c1786tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33300c03303f000c303003c000c
noncomputable def c1786tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300b3c10008cc1cf300c1c3043c1
noncomputable def c1786tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1786tll c1786tlr
noncomputable def c1786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf0f30fcf0333f3803303ccccecc380ce303b3023c0800e0c383ce
noncomputable def c1786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1786tl c1786tr
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1786t⟩
theorem c1786tll_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786tll.values = true := by
  decide +kernel
theorem c1786tlr_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786tlr.values = true := by
  decide +kernel
theorem c1786tl_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1786tll c1786tlr (by decide +kernel) c1786tll_closed c1786tlr_closed
theorem c1786tr_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786tr.values = true := by
  decide +kernel
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1786tl c1786tr (by decide +kernel) c1786tl_closed c1786tr_closed
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 835843297
noncomputable def c1787tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30400c1c030700f0000c0c030003c0c00c
noncomputable def c1787tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c080302c0c08300200f0703c130f073002
noncomputable def c1787tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c1787tll c1787tlr
noncomputable def c1787trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c38030ec0c3b3f02c3c08cf020fc08300e
noncomputable def c1787trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fcc03f3c0fcc00f3cc33b0033300cf00f3
noncomputable def c1787tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1787trl c1787trr
noncomputable def c1787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c1787tl c1787tr
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1787t⟩
theorem c1787tll_closed : every (GhostNGram.checkLocal c1787M c1787S 2) c1787tll.values = true := by
  decide +kernel
theorem c1787tlr_closed : every (GhostNGram.checkLocal c1787M c1787S 2) c1787tlr.values = true := by
  decide +kernel
theorem c1787tl_closed : every (GhostNGram.checkLocal c1787M c1787S 2) c1787tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c1787tll c1787tlr (by decide +kernel) c1787tll_closed c1787tlr_closed
theorem c1787trl_closed : every (GhostNGram.checkLocal c1787M c1787S 2) c1787trl.values = true := by
  decide +kernel
theorem c1787trr_closed : every (GhostNGram.checkLocal c1787M c1787S 2) c1787trr.values = true := by
  decide +kernel
theorem c1787tr_closed : every (GhostNGram.checkLocal c1787M c1787S 2) c1787tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1787trl c1787trr (by decide +kernel) c1787trl_closed c1787trr_closed
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 2) c1787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c1787tl c1787tr (by decide +kernel) c1787tl_closed c1787tr_closed
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 835851337
noncomputable def c1788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc330ccc0333f0003030cc3c0f3003c0c3000c3030ccc03f0
noncomputable def c1788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcccce0c38f0e3f380cd0c083c10304cc13f04c0e
noncomputable def c1788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1788tl c1788tr
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1788t⟩
theorem c1788tl_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tl.values = true := by
  decide +kernel
theorem c1788tr_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tr.values = true := by
  decide +kernel
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1788tl c1788tr (by decide +kernel) c1788tl_closed c1788tr_closed
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 835859337
noncomputable def c1789tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c10c304c00c0000400c1cc0c000f0000c0c0300c0c300f0
noncomputable def c1789tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc000b00cd30334000200037000d00f0703c130f0400cd
noncomputable def c1789tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c1789tll c1789tlr
noncomputable def c1789trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e00c38cf020fc0b3f0230c080f02cc0080302c0c0b0f02
noncomputable def c1789trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fcf00f300fcf03f3000ccc03330c3830cecc33800f3
noncomputable def c1789tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197390) c1789trl c1789trr
noncomputable def c1789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c1789tl c1789tr
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1789t⟩
theorem c1789tll_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tll.values = true := by
  decide +kernel
theorem c1789tlr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tlr.values = true := by
  decide +kernel
theorem c1789tl_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c1789tll c1789tlr (by decide +kernel) c1789tll_closed c1789tlr_closed
theorem c1789trl_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trl.values = true := by
  decide +kernel
theorem c1789trr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trr.values = true := by
  decide +kernel
theorem c1789tr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197390) c1789trl c1789trr (by decide +kernel) c1789trl_closed c1789trr_closed
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c1789tl c1789tr (by decide +kernel) c1789tl_closed c1789tr_closed
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 835867337
noncomputable def c1790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3333ccc0303f0cfc330c03c33303cc0c3000c30300cc30f0
noncomputable def c1790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcccce0c38f0e3f383020038fc133043c10334c0e
noncomputable def c1790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1790tl c1790tr
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1790t⟩
theorem c1790tl_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tl.values = true := by
  decide +kernel
theorem c1790tr_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tr.values = true := by
  decide +kernel
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1790tl c1790tr (by decide +kernel) c1790tl_closed c1790tr_closed
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 835891337
noncomputable def c1791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330cc3333f0c3c03f0c0333303cc0c3000c30300cc00f0
noncomputable def c1791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcccce0c38f0e3f380cd0c083c10304cc13f04c0e
noncomputable def c1791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1791tl c1791tr
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1791t⟩
theorem c1791tl_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tl.values = true := by
  decide +kernel
theorem c1791tr_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tr.values = true := by
  decide +kernel
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1791tl c1791tr (by decide +kernel) c1791tl_closed c1791tr_closed
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 835907337
noncomputable def c1792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cccf3300c0fc33f0cc30f3003c0c3000c3030ccc30f0
noncomputable def c1792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f33c38cce3f383023038fc133043c1033430e
noncomputable def c1792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1792tl c1792tr
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1792t⟩
theorem c1792tl_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792tl.values = true := by
  decide +kernel
theorem c1792tr_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792tr.values = true := by
  decide +kernel
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1792tl c1792tr (by decide +kernel) c1792tl_closed c1792tr_closed
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 835931337
noncomputable def c1793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc30f0cc0333f00030c0cc3c0f3003c0c3000c3030ccc03f0
noncomputable def c1793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f3333830e3c38fce0c08fc103f4cc1cf300c10f04c0e
noncomputable def c1793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c1793tl c1793tr
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1793t⟩
theorem c1793tl_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793tl.values = true := by
  decide +kernel
theorem c1793tr_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793tr.values = true := by
  decide +kernel
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c1793tl c1793tr (by decide +kernel) c1793tl_closed c1793tr_closed
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 835939337
noncomputable def c1794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x307c01fc070ccc03330ccf303f003c30f0ccc0030c0c0c303cc33f0
noncomputable def c1794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33f380f33c38c0e0c38cce03f4c3d3cf4fc1f3043c1ff04302
noncomputable def c1794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1794tl c1794tr
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1794t⟩
theorem c1794tl_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tl.values = true := by
  decide +kernel
theorem c1794tr_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tr.values = true := by
  decide +kernel
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1794tl c1794tr (by decide +kernel) c1794tl_closed c1794tr_closed
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 835947337
noncomputable def c1795tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cccf3300c0fc33f0cc30f3003c0c3000c3030ccc30f0
noncomputable def c1795tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f33c38cce3f383023038fc133043c103f430e
noncomputable def c1795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1795tl c1795tr
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1795t⟩
theorem c1795tl_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tl.values = true := by
  decide +kernel
theorem c1795tr_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tr.values = true := by
  decide +kernel
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1795tl c1795tr (by decide +kernel) c1795tl_closed c1795tr_closed
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 835971337
noncomputable def c1796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cccf3300c0fc33f0cc30f3003c0c3000c3030ccc30f0
noncomputable def c1796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f33c38cce3f383023038fc133043c103f430e
noncomputable def c1796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1796tl c1796tr
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1796t⟩
theorem c1796tl_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tl.values = true := by
  decide +kernel
theorem c1796tr_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tr.values = true := by
  decide +kernel
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1796tl c1796tr (by decide +kernel) c1796tl_closed c1796tr_closed
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 835979337
noncomputable def c1797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cccf3300c0fc33f0cc30f3003c0c3000c3030ccc30f0
noncomputable def c1797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f33c38cce3f383023038fc133043c103f430e
noncomputable def c1797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1797tl c1797tr
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1797t⟩
theorem c1797tl_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797tl.values = true := by
  decide +kernel
theorem c1797tr_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797tr.values = true := by
  decide +kernel
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1797tl c1797tr (by decide +kernel) c1797tl_closed c1797tr_closed
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 835995337
noncomputable def c1798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cccf3300c0fc33f0cc30f3003c0c3000c3030ccc30f0
noncomputable def c1798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f33c38cce3f383023038fc133043c103f430e
noncomputable def c1798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1798tl c1798tr
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1798t⟩
theorem c1798tl_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tl.values = true := by
  decide +kernel
theorem c1798tr_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tr.values = true := by
  decide +kernel
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1798tl c1798tr (by decide +kernel) c1798tl_closed c1798tr_closed
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 835843357
noncomputable def c1799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cc300730ccfc300cc3300f0c3c033000c3030ccc03f0
noncomputable def c1799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcccce0c38f0e3f3830200383c10304cc13f04c0e
noncomputable def c1799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1799tl c1799tr
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1799t⟩
theorem c1799tl_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799tl.values = true := by
  decide +kernel
theorem c1799tr_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799tr.values = true := by
  decide +kernel
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1799tl c1799tr (by decide +kernel) c1799tl_closed c1799tr_closed
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 835843377
noncomputable def c1800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c13008cc103070c10f0700cc3300f000c30300fc33cc
noncomputable def c1800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf3f3c0cc0f3c3cf30e3338c0ecc08f020c38fce
noncomputable def c1800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1800tl c1800tr
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1800t⟩
theorem c1800tl_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800tl.values = true := by
  decide +kernel
theorem c1800tr_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800tr.values = true := by
  decide +kernel
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1800tl c1800tr (by decide +kernel) c1800tl_closed c1800tr_closed
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part130
