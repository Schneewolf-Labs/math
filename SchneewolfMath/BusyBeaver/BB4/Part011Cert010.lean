import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def c294M : Machine 4 := unpackMachine4 1025889287
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0c000043fc00c030330c0c3000cc00000030000030033c0
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f333fccc033303ccccf3000c800f2000f4033d03cf40cf2
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 2) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 1093089287
noncomputable def c295tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30cc00030c0c3c000c00000c000c030c0
noncomputable def c295tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf070c133043c1cc04f0100070010c040c1
noncomputable def c295tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c295tll c295tlr
noncomputable def c295trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0380f2c3c800eccf403200f703d0cf4332
noncomputable def c295trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30ccf33303cc033cc380cec33b033
noncomputable def c295tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c295trl c295trr
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c295t⟩
theorem c295tll_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tll.values = true := by
  decide +kernel
theorem c295tlr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tlr.values = true := by
  decide +kernel
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c295tll c295tlr (by decide +kernel) c295tll_closed c295tlr_closed
theorem c295trl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295trl.values = true := by
  decide +kernel
theorem c295trr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295trr.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c295trl c295trr (by decide +kernel) c295trl_closed c295trr_closed
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 1096289287
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f040c13307301c0043013c04f0c3300c0c03000003000f00c300001
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cf333cc3b00e0c3b0cec3c833203cb33dc0f433d00c800e
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 1099489287
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc13c04cc10c04001c00730130330c03300f000000c000300f0c
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cf333cc3b00e0c3b0cec3c833203cb33dc0f433d00c800e
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 1102689287
noncomputable def c298tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc10cc073301c0c07000100c04c301cc030c0c00c03000c0000003000c03000001
noncomputable def c298tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc033000cf0033c0038c0f200038c00e003cb003d000cb30c13030430c1000f700f2
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c298t⟩
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tl.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tr.values = true := by
  decide +kernel
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 1109089287
noncomputable def c299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03b03300f403203c80010c040c00000c003030cc1
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c299t⟩
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  decide +kernel
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 1112289287
noncomputable def c300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f04f013304301c004c01cc04f0c3300c0c03000003000f00c300001
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cf333cc3b0f2c03b0cecccb0320ccb33dc0f433d00c80f2
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c300t⟩
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tl.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 1125089287
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c04cc10c04001c00730130330c03300f000000c000300f0c
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccf0f3c3fb03eccfb03303c80320cc833d00f703dccf70f2
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 1141089287
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fc10c30433c100004330c0fc3003010ff000cc00cf0000c00000030000c300300c
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff3333ccc3f3300ccc3fe33ff8c0f3303f80cf2300f8003200cf40f3d003c8ccfe
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 2) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 1144289287
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0fb03300f403203c80010c040c00000c003030cc1
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 1147489287
noncomputable def c304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfcf2c0f80f200f403233c8cc10004301303000030000c0f033cc1
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c304t⟩
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  decide +kernel
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 1153889287
noncomputable def c305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2c0cc0f200f403233cbc0c00040c00000c003030301
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c305t⟩
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  decide +kernel
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 3777889287
noncomputable def c306tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc03303c030f00300cc0300c0c00000030000030003c0
noncomputable def c306tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c043301ccc040f0100c070301cc3300001c0004c301
noncomputable def c306tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c306tll c306tlr
noncomputable def c306trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c80032003cb00f2c00f400fd0fc073f01000f700fd
noncomputable def c306trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cf3003c03cfc0f3c30f3c0fc8c3f2300cf30f3
noncomputable def c306tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c306trl c306trr
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52993) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c306t⟩
theorem c306tll_closed : every (GhostNGram.checkLocal c306M c306S 2) c306tll.values = true := by
  decide +kernel
theorem c306tlr_closed : every (GhostNGram.checkLocal c306M c306S 2) c306tlr.values = true := by
  decide +kernel
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 2) c306tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c306tll c306tlr (by decide +kernel) c306tll_closed c306tlr_closed
theorem c306trl_closed : every (GhostNGram.checkLocal c306M c306S 2) c306trl.values = true := by
  decide +kernel
theorem c306trr_closed : every (GhostNGram.checkLocal c306M c306S 2) c306trr.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 2) c306tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c306trl c306trr (by decide +kernel) c306trl_closed c306trr_closed
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 2) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52993) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 11457889287
noncomputable def c307tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff00cc0f300fc03c03f000000c00f0000c0
noncomputable def c307tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d0c0403d30f4fcc3c300cc3330001
noncomputable def c307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c307tll c307tlr
noncomputable def c307trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30fcb033ccccf3200c8c320cc80f2
noncomputable def c307trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfcc3f0cf0f3f00fcfccff3003c30f
noncomputable def c307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c307trl c307trr
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c307t⟩
theorem c307tll_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tll.values = true := by
  decide +kernel
theorem c307tlr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tlr.values = true := by
  decide +kernel
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c307tll c307tlr (by decide +kernel) c307tll_closed c307tlr_closed
theorem c307trl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307trl.values = true := by
  decide +kernel
theorem c307trr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307trr.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c307trl c307trr (by decide +kernel) c307trl_closed c307trr_closed
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 16577889287
noncomputable def c308tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x488002189b0442209d8626c12288009989b108a20026626c8a288009989b00000002754108a26c009d5041b207000002000000000000801b107000002000042c00000802289b00275420
noncomputable def c308tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x2289074d8627c00489d5253a22241074d8627c12241d36189f1089074d8627c00441d36189f0441074d8627c89088276189b0010b0000967400010036189f1041074d8627c
noncomputable def c308tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 286019217285740) c308tlll c308tllr
noncomputable def c308tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x84010000027541005040b09d516948902c27545a52289b0000040142289d5253a2228a275494e8841089d5253a22242275494e8812289d5253a20440b09d51694
noncomputable def c308tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x48a209d5256d42288275495b4441f09d3614d4107c274d8536241f09d3614d1226c000084d5089b0027613589b100002747626c800009d1d00010000274b4011f0003614d
noncomputable def c308tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 607596138465289) c308tlrl c308tlrr
noncomputable def c308tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 74914787315336) c308tll c308tlr
noncomputable def c308trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x11089494e422504225253908942241494e422628905253908900489494e422504105253908989041494e42240110525390898a26c000265d400045253908911041494e4224489052539089
noncomputable def c308trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x2241075494b3a12241d5252ce8011075494b3a11041d5252ce9041075494b3a89b1000001c0a26c80000070212289494e422508a2525390898a289494e4224000400000b0a
noncomputable def c308trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 602679782117513) c308trll c308trlr
noncomputable def c308trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1089074d4df2f8a241d3537cbd041074d4df2f89041d3537cbc489074d4df2f0001003537cbc011074d4df2f8a241d5252ce8000400274b5210b580000342c441074d4df2f
noncomputable def c308trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x2242209d35b8742288009d6e1c012200035b8711088274d6e1d042209d35b878902c274d4d6e28a200009b670042c000d4d6c440b09d3535b4102c274d4d6c48a200001b87
noncomputable def c308trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 284593125543251) c308trrl c308trrr
noncomputable def c308tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 290891512761146) c308trl c308trr
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 607626368197997) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x1d52500274275409d34000d000080000), (unpackWindows 23 3 6 0x228a24228848a28908904221108801228a26e28904224048908904104101104001108902d040b1102c010b89b2226c4000100000), c308t⟩
theorem c308tlll_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tlll.values = true := by
  decide +kernel
theorem c308tllr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tllr.values = true := by
  decide +kernel
theorem c308tll_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 286019217285740) c308tlll c308tllr (by decide +kernel) c308tlll_closed c308tllr_closed
theorem c308tlrl_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tlrl.values = true := by
  decide +kernel
theorem c308tlrr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tlrr.values = true := by
  decide +kernel
theorem c308tlr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 607596138465289) c308tlrl c308tlrr (by decide +kernel) c308tlrl_closed c308tlrr_closed
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 74914787315336) c308tll c308tlr (by decide +kernel) c308tll_closed c308tlr_closed
theorem c308trll_closed : every (GhostNGram.checkLocal c308M c308S 2) c308trll.values = true := by
  decide +kernel
theorem c308trlr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308trlr.values = true := by
  decide +kernel
theorem c308trl_closed : every (GhostNGram.checkLocal c308M c308S 2) c308trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 602679782117513) c308trll c308trlr (by decide +kernel) c308trll_closed c308trlr_closed
theorem c308trrl_closed : every (GhostNGram.checkLocal c308M c308S 2) c308trrl.values = true := by
  decide +kernel
theorem c308trrr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308trrr.values = true := by
  decide +kernel
theorem c308trr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 284593125543251) c308trrl c308trrr (by decide +kernel) c308trrl_closed c308trrr_closed
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 290891512761146) c308trl c308trr (by decide +kernel) c308trl_closed c308trr_closed
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 2) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 607626368197997) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 142689367
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000c03d00c80f230300010000c000300301
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 206689367
noncomputable def c310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000c03d00c80f230300010000c000300301
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c310t⟩
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  decide +kernel
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 270689367
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000c03d00c80f230300010000c000300301
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 782689367
noncomputable def c312tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c3303cc030300c00000c003c030c0
noncomputable def c312tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33073013c04c01c330001c004301
noncomputable def c312tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c312tll c312tlr
noncomputable def c312trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333200cb0320ccb33dc0f4c3d0cf4f3d
noncomputable def c312trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0330ccf00e03cb0f2003b30e
noncomputable def c312tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c312trl c312trr
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c312t⟩
theorem c312tll_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tll.values = true := by
  decide +kernel
theorem c312tlr_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tlr.values = true := by
  decide +kernel
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c312tll c312tlr (by decide +kernel) c312tll_closed c312tlr_closed
theorem c312trl_closed : every (GhostNGram.checkLocal c312M c312S 1) c312trl.values = true := by
  decide +kernel
theorem c312trr_closed : every (GhostNGram.checkLocal c312M c312S 1) c312trr.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c312trl c312trr (by decide +kernel) c312trl_closed c312trr_closed
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 846689367
noncomputable def c313tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30330c03303cc03c03f000000c00f0000c0
noncomputable def c313tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf01c004301cc070cc3c33f0c0330001
noncomputable def c313tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c313tll c313tlr
noncomputable def c313trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c320ccb332ccf4f3dc0f4c3d0cf4032
noncomputable def c313trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333300cf0330ccf00ec3c8cf20038c0e
noncomputable def c313tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c313trl c313trr
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c313t⟩
theorem c313tll_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tll.values = true := by
  decide +kernel
theorem c313tlr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tlr.values = true := by
  decide +kernel
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c313tll c313tlr (by decide +kernel) c313tll_closed c313tlr_closed
theorem c313trl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313trl.values = true := by
  decide +kernel
theorem c313trr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313trr.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c313trl c313trr (by decide +kernel) c313trl_closed c313trr_closed
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 910689367
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cc00e00c80f200cc0010c040c00000c00303003d
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 1102689367
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3803300f403203c80010c040c00000c0030300c1
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 286689367
noncomputable def c316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000c03d00c80f230300010000c000300301
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c316t⟩
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  decide +kernel
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part011
