import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c302M : Machine 4 := unpackMachine4 8513879257
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f703103c70f1f030ccc00c3c303033ccc
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cff2ffc8c33f3c83f2f3f7c3233cb3f2
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 9793879257
noncomputable def c303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3dc3c703d30f7ccc00c3c3033300f1
noncomputable def c303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fffc8c33f0cf3f2f3f7c320fc8ff2
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c303t⟩
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  decide +kernel
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 12353879257
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cb03d33f7cfdf3300f100c3c3033330f1
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fc33003f00f00cf033cfc8ff2ffc8c33
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 14913879257
noncomputable def c305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffff230cf3f2f0c83f23fc8cfdc3c703df330030f0c0ccc03c7cfd
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c305t⟩
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  decide +kernel
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 17473879257
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffff230cf3f2f0c83f23fc8cfdc3c703df330030f0c0ccc03c7cfd
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 18753879257
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f70f1c0f7ccc00c3c3033300f1
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc33f0ccff2f0c83f2cfcbff2
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 21313879257
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffff230cf3f2f0c83f23fc8cfdc3c703df330030f0c0ccc03c7cfd
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 22593879257
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffff230cf3f2f0c83f23fc8cfdc3c703df330030f0c0ccc03c7cfd
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 897879257
noncomputable def c310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33cfc8ff2ffcb0f1c0f7ccc00c0ccc03c43f2
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c310t⟩
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  decide +kernel
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 1025879257
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc8c33cfcb03d0fc8ff2c3c7ccc03c70cc00c00cc333003d
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 4929879257
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303fff230cf3f2c0c83f23fc80fdc3c703df33003030c0ccc03c70fd
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 12609879257
noncomputable def c313t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03f300f0003c3033cc0ccc00f00fc800fd303f400f1000c030cc300f40033
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c313t⟩
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 2) c313t.values = true := by
  decide +kernel
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 17729879257
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c703d03f7ccc00c3c3033300f1
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffc8c3330ff3f2f3f7c320fc8ff2
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 25409879257
noncomputable def c315tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f203fc80ffd303f4c3fd33ff400f103fc433cc000c030cc0ff30c03d
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fffcfffc0fff0cfff33ff33ffcc0ffcc3fc3ff30cfcc0ff3cc0fcc3ff
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c315t⟩
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tl.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 2) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 1157079257
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f1c0f4031c0c40f1f030ccc00c000c3033ccc
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cfff2033b0ce0fcb3f2c3c8cf2f3c8ff2
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 1160279257
noncomputable def c317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc338c33ffcb3f23fc80cec0f70f100f7ccc00c0ccc03c43f2
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c317t⟩
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  decide +kernel
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 1189079257
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc0c40f1c3c4ccc00c0c0cf033ccc
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fec3f8ff2f3c83f2cfcbff2
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 1192279257
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c0f4c3df0f40f100c0cccf3330f1
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcfe30cf0fe3fcbff203f8cfe
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 1211479257
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fe30cfff2cfc8ff203fb0f1c0f7ccc00c0ccc03c43f2
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 2497879257
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f1c0f4031c0c40f1f030ccc00c000c3033ccc
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33fff230cc0cf0fcb3f2c3c8cf2f3c8ff2
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 8897879257
noncomputable def c322tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc30fc0cff030330cfccc00c0c000c033303ccc03c0c
noncomputable def c322tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f1f0cc400f1303c403310c330f0ccfc330c331
noncomputable def c322tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c322tll c322tlr
noncomputable def c322trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf2033c83cf23f3c8fcfdf00f40cfd0f3f7fcfd
noncomputable def c322trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0cf3cc3ff30f3033f30330cfc8f3f2fcfc8330f
noncomputable def c322tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c322trl c322trr
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c322t⟩
theorem c322tll_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tll.values = true := by
  decide +kernel
theorem c322tlr_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tlr.values = true := by
  decide +kernel
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c322tll c322tlr (by decide +kernel) c322tll_closed c322tlr_closed
theorem c322trl_closed : every (GhostNGram.checkLocal c322M c322S 2) c322trl.values = true := by
  decide +kernel
theorem c322trr_closed : every (GhostNGram.checkLocal c322M c322S 2) c322trr.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c322trl c322trr (by decide +kernel) c322trl_closed c322trr_closed
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 2) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 16577879257
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c0f4c3df0f40f100c0cccf3330f1
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ffc333fcbff230cc0ff
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 21697879257
noncomputable def c324tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x74c964f511004d32593d44459350026158b000072593d4440004c964f511074d40098562c4d350026158b001d40098562c0000000000c0000070000d41401350026158b144d40098562c
noncomputable def c324tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1d45802593d61351600964f585964c964f5110000700964f500005802593d6135132593d4440164c964f511164d32593d4444d34c964f511144d32593d4441d44c964f511145932593d444
noncomputable def c324tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128450217366596) c324tlll c324tllr
noncomputable def c324tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x75000002c3400002593db1d59658001d59f000160098567c000000003140535160007567c01658001d59f000002593566c5165802593d61659600964f581d458001d59f145960007567c
noncomputable def c324tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x4d350964f456544d42593d15900750964f456404d42593d1591d350964f456544d400964b3d5935002592cf474d400964b3d0075002592cf404d400964b3d4d35002592cf400002593d159
noncomputable def c324tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 94499135285) c324tlrl c324tlrr
noncomputable def c324tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 6141813083992) c324tll c324tlr
noncomputable def c324trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x165800097e140000003147025965800007dd4751600025f854d45800097e1545962593d15959658964f456535162593d15900058964f456475162593d15901658964f4565459600001f75
noncomputable def c324trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x164d93d14d49459364f453525934d93d14d48751364f453524d44d93d14d4874d364f453524d34d93d14d4801d364f453520001d93d14d48001364f453520134d93d14d4944d364f45352
noncomputable def c324trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1693730562) c324trll c324trlr
noncomputable def c324trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x165993d14d69459664f4535a0005993d14d68751664f4535a4d45993d14d6934d464f4535a5135193d14d6804d464f4535a0000193d14d6801d464f4535a1d35193d14d6964d464f4535a
noncomputable def c324trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x51658000965fd65960002597f4d42c0009859c059f0002616701658000965fc01d40002592f0006c025934fd459f00001d271d42c0000240d659f000009035967c0000749c750b00026167
noncomputable def c324trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 393171589944154) c324trrl c324trrr
noncomputable def c324tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 393158705042258) c324trl c324trr
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 392337302999385) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0x2592593c00090000c0000), (unpackWindows 26 3 6 0x5965945960165935161d45800165935144d44d35074d40135001d45964d45930164d35131d44d64d35134d34d31d34c04d30074c00130001c0000), c324t⟩
theorem c324tlll_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tlll.values = true := by
  decide +kernel
theorem c324tllr_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tllr.values = true := by
  decide +kernel
theorem c324tll_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128450217366596) c324tlll c324tllr (by decide +kernel) c324tlll_closed c324tllr_closed
theorem c324tlrl_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tlrl.values = true := by
  decide +kernel
theorem c324tlrr_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tlrr.values = true := by
  decide +kernel
theorem c324tlr_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 94499135285) c324tlrl c324tlrr (by decide +kernel) c324tlrl_closed c324tlrr_closed
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 6141813083992) c324tll c324tlr (by decide +kernel) c324tll_closed c324tlr_closed
theorem c324trll_closed : every (GhostNGram.checkLocal c324M c324S 2) c324trll.values = true := by
  decide +kernel
theorem c324trlr_closed : every (GhostNGram.checkLocal c324M c324S 2) c324trlr.values = true := by
  decide +kernel
theorem c324trl_closed : every (GhostNGram.checkLocal c324M c324S 2) c324trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1693730562) c324trll c324trlr (by decide +kernel) c324trll_closed c324trlr_closed
theorem c324trrl_closed : every (GhostNGram.checkLocal c324M c324S 2) c324trrl.values = true := by
  decide +kernel
theorem c324trrr_closed : every (GhostNGram.checkLocal c324M c324S 2) c324trrr.values = true := by
  decide +kernel
theorem c324trr_closed : every (GhostNGram.checkLocal c324M c324S 2) c324trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 393171589944154) c324trrl c324trrr (by decide +kernel) c324trrl_closed c324trrr_closed
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 393158705042258) c324trl c324trr (by decide +kernel) c324trl_closed c324trr_closed
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 2) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 392337302999385) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 24257879257
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ffff2cfc8ff230cf0f1c0f7ccc00c0ccc03c43f2
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 1895257
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fd0fcb0fd0fc703d0ff4ccc3f303f000c0cf03fc00f1
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 94703257
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3030fc83cec3f4ff1c0f73fd33c4fcc03c43f000c00f033303f1
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 158703257
noncomputable def c328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce0c0f3fdc0f70fd0fc8cf10fc4fcc00c0ccc03c4ff1
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c328t⟩
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  decide +kernel
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 222703257
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c03f200f3830f1000c030cc003c4c03d
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 2) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 414703257
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce0c0f3fdccf70fd0fc8cf13fc4fcc00c0ccc03c703d
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 542703257
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf10fc4ccc00c0c303cc0fcc
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c3f20f3b3fdccf40fdc3f4032
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 606703257
noncomputable def c332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3030fcb0fdcff43cec0f4cf13fc4fcc00c0ccc03c733d
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c332t⟩
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  decide +kernel
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 734703257
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc3f20f383fdc0f70fdcff43f103c4cf1333003033c0ff03f30ff1
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 798703257
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf38333c3f73fd0fc8cf13fc4fcc00c0ccc03c703d
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 1054703257
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3330fc83cec3f703dccf73fd0fc40f133c4ccc00c00f03f30ff1
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 1118703257
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce0ccf3fdccf70fd0fc8cf13fc4fcc00c0ccc03c703d
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 1246703257
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ccc0f30fcb0fdcff43cec0f4cf13fc4fcc00c0ccc03c733d
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 126703257
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf10fc43cc00c00cc3330fcc
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3f20ff83fdc0f40fdc3f73fd
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 190703257
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c30fc83fe0ff40fdc3f73fd3fc4cf10fc4fcc00c0ccc03c703d
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 254703257
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0f0c3f2c3f73fd03f8cf13fc4fcc00c0ccc03c703d
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 446703257
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83c3cff733dc3f43f23fc40f133c4ccc00c03303f3303d
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 574703257
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f133c4ccc00c0cf03fc0fcc
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3f20ffb3fdc0f70fd0ff4332
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 638703257
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3000c3030fcb0fdcff43fec0f4cf13fc4fcc00c0ccc03c733d
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 766703257
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83f3c3f73fd0fc8cf13fc4fcc00c0ccc03c703d
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 830703257
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc3f20ffb3fd33f43fd3ff703d0fc4ff103c40303330fcc33c70fd
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 1086703257
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83f3cff703dc3f43f20fc40f133c4ccc00c03f03f30ff1
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 1150703257
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0fcf3fdc0f70fd0fc8cf10fc4fcc00c0ccc03c4ff1
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 1214703257
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83f3c3f73fd0fc8cf13fc4fcc00c0ccc03c703d
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 1278703257
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83f3c3f73fd0fc8cf13fc4fcc00c0ccc03c703d
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 203519257
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f203f70fd00c80f1c3c4ccc00c0c30f33303d
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0fcc30f0f3c3033b0ceffc800ec038cc3
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 213119257
noncomputable def c351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330c3c3cc383f2c0380ceccf40f1c0f433000c0c3033300fd
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c351t⟩
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  decide +kernel
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 222719257
noncomputable def c352tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1f33303103c7c0c00c0c303030ccc
noncomputable def c352tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cf2f3c80f203f70fdc0cb0f2
noncomputable def c352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c352tll c352tlr
noncomputable def c352trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc03f00c0ce3fcbff2c03b0ce
noncomputable def c352trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0fcc33c0ff03330c3c3
noncomputable def c352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c352trl c352trr
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c352t⟩
theorem c352tll_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tll.values = true := by
  decide +kernel
theorem c352tlr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tlr.values = true := by
  decide +kernel
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c352tll c352tlr (by decide +kernel) c352tll_closed c352tlr_closed
theorem c352trl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352trl.values = true := by
  decide +kernel
theorem c352trr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352trr.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c352trl c352trr (by decide +kernel) c352trl_closed c352trr_closed
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 229119257
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd33cb03d03c70f103f4cccf330c0c00c0c30f033031
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0c3c3330fcc3cf0f03e03f8ff20fcb3f2ffcb0fe
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 245119257
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40f10fc703d3fc0ccc00c0cf00fc0fcc
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f3fe330c3c303fb0fecff43f2c0f83fe
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 248319257
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f43f13fc40f100c0ccc3f30cf1
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3fe330f0fecff43f2c0f83fe
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 1537919257
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3c03fff2cfc8ff2330f0f1c0f7ccc00c0ccc03c43f2
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 7937919257
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc3c0cf0f0c3f2330f00fccf40f1c0f433000c0c3033300fd
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 10497919257
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfd0ff703d3f300f1c3f4ff0ffc0cf000c3c30f3c0ccc
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cf3f0f00fc33c3f2330c3323ff4c323cc83c3
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 20737919257
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40f10fc703d3fc0ccc00c0cf00fc0fcc
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff0f0cfc3cff43f2330f03f
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 385919257
noncomputable def c360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcc3c0f43f233300300c300f1
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c360t⟩
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  decide +kernel
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 1729919257
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf1300f4c0f100cc400f1033c4f0cc0f330330c000c0030c0c330fccc
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcc30333c0cc30c30cf0c30f30c0cf200fcbc33d00cf4c33d0ccf433f2
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 2) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 3009919257
noncomputable def c362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33d00f703d03c4331ccc70f1f333f0c3333c0c00c0c0c3c33031
noncomputable def c362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff30c0c3330c0cf3fcbcf20fc80f23cf7f3d33cbff2
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c362t⟩
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tl.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tr.values = true := by
  decide +kernel
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 5569919257
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c03d00cf4ccf1003c4c0f1300f43ccc3f33030cc000c0330c3c3300331
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f0333c3cc33c30c0cc33f30c33f20030c0cf2f0cf4333d00fc830c3
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 2) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 8129919257
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303d03c70f10cc7cccc0c7331fc3030c3c30c0c00c0330f030ccc
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf330fff2030fcc30fc8cf2f3cbf3dccf4f3d03c8ff2
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 9409919257
noncomputable def c365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f433d03c4331ccc70f1f333f0c3333c0c00c0c0c3c33031
noncomputable def c365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff30c0c3330c0cf3fcbcf20fc80f23cf7f3d33cbff2
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c365t⟩
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tl.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tr.values = true := by
  decide +kernel
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 10689919257
noncomputable def c366tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cc3ff30f0cc0f330fccc0cc303f0c000c030f00f3c030cc
noncomputable def c366tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33df0cf4c03df00f4033d333c4c3f103cc400f1303c4cff1
noncomputable def c366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c366tll c366tlr
noncomputable def c366trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf200fcbc3fdf3ff40332f03f7ccfd33cf7cf3d0fcf403fd
noncomputable def c366trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333cf3c303f0cffc30330c3cc30ffc830c33c30cfcc3
noncomputable def c366tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c366trl c366trr
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c366t⟩
theorem c366tll_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tll.values = true := by
  decide +kernel
theorem c366tlr_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tlr.values = true := by
  decide +kernel
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c366tll c366tlr (by decide +kernel) c366tll_closed c366tlr_closed
theorem c366trl_closed : every (GhostNGram.checkLocal c366M c366S 2) c366trl.values = true := by
  decide +kernel
theorem c366trr_closed : every (GhostNGram.checkLocal c366M c366S 2) c366trr.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c366trl c366trr (by decide +kernel) c366trl_closed c366trr_closed
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 2) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 11969919257
noncomputable def c367tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30313333ccc00c4f0c00c0c0cf033f0c
noncomputable def c367tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2ccf4f3dfcf703dccc40f1c3c433d
noncomputable def c367tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c367tll c367tlr
noncomputable def c367trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc30c0c0c3330fff2f3c83f23fc8003
noncomputable def c367trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf0f303fc0f0c3ff0f
noncomputable def c367tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c367trl c367trr
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c367t⟩
theorem c367tll_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tll.values = true := by
  decide +kernel
theorem c367tlr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tlr.values = true := by
  decide +kernel
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c367tll c367tlr (by decide +kernel) c367tll_closed c367tlr_closed
theorem c367trl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367trl.values = true := by
  decide +kernel
theorem c367trr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367trr.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c367trl c367trr (by decide +kernel) c367trl_closed c367trr_closed
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 14529919257
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f433d03c4331ccc70f1f333f0c3333c0c00c0c0c3c33031
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff30c0c3330c0ff3fcbcf20fc80f23cf7f3d33cbff2
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 15809919257
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3dc0f4c3d03c4331ccc70f1f333f0c3333c0c00c0c0c3c33031
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff330fff2030fcc30fc8cf2f3cbf3dccf4f3d03c8ff2
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 18369919257
noncomputable def c370tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313333cccc0c4f0c00c0c0cf033f0c
noncomputable def c370tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf433dccf4c3d03c70f1c0f7c3d
noncomputable def c370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c370tll c370tlr
noncomputable def c370trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ffcbc03fc0c3f203c8cf2f3c8ff2
noncomputable def c370trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcf3ff30cc3ff0fff3f
noncomputable def c370tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c370trl c370trr
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c370t⟩
theorem c370tll_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tll.values = true := by
  decide +kernel
theorem c370tlr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tlr.values = true := by
  decide +kernel
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c370tll c370tlr (by decide +kernel) c370tll_closed c370tlr_closed
theorem c370trl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370trl.values = true := by
  decide +kernel
theorem c370trr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370trr.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c370trl c370trr (by decide +kernel) c370trl_closed c370trr_closed
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 20929919257
noncomputable def c371tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f30cccf3303ccf030f0c00c03f03033f0c
noncomputable def c371tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf73f1c0f433d03c70f1c0c4331ccc43f1
noncomputable def c371tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c371tll c371tlr
noncomputable def c371trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc8cf2f3c83f20ff73fdfcf40fdc3f40f2
noncomputable def c371trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffff0c0ff33fc3c3030ccc3f30cfc3
noncomputable def c371tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c371trl c371trr
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c371t⟩
theorem c371tll_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tll.values = true := by
  decide +kernel
theorem c371tlr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tlr.values = true := by
  decide +kernel
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c371tll c371tlr (by decide +kernel) c371tll_closed c371tlr_closed
theorem c371trl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371trl.values = true := by
  decide +kernel
theorem c371trr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371trr.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c371trl c371trr (by decide +kernel) c371trl_closed c371trr_closed
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 22209919257
noncomputable def c372tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30310cc7ccc3f33fcc3c33f0c00c0c0cf030ccc
noncomputable def c372tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f733d3cf7f3dcfc703d03c70f10fc433d
noncomputable def c372tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c372tll c372tlr
noncomputable def c372trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c3f23fcbff203c8cf2cff4ffdfff7cf2
noncomputable def c372trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfffff0c0fff30c3c33f0ccff
noncomputable def c372tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c372trl c372trr
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c372t⟩
theorem c372tll_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tll.values = true := by
  decide +kernel
theorem c372tlr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tlr.values = true := by
  decide +kernel
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c372tll c372tlr (by decide +kernel) c372tll_closed c372tlr_closed
theorem c372trl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372trl.values = true := by
  decide +kernel
theorem c372trr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372trr.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c372trl c372trr (by decide +kernel) c372trl_closed c372trr_closed
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 23489919257
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300f7c03d003c4c0f1333c43ccc3f33030cc000c0330c3c3300331
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f30c0cff3c30c0cc30f30c03f20cfc8333d30cf7c33d033c830c3
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 2) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 24769919257
noncomputable def c374tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c7ccc3f33fcc3c33f0c00c0c0cf030ccc
noncomputable def c374tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d0cf733d3cf73f1ccc40f1c3c703d
noncomputable def c374tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c374tll c374tlr
noncomputable def c374trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc33fcbff2030fcf2cff40f233c83f2
noncomputable def c374trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0f0cfc3ff0ccff
noncomputable def c374tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c374trl c374trr
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c374t⟩
theorem c374tll_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tll.values = true := by
  decide +kernel
theorem c374tlr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tlr.values = true := by
  decide +kernel
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c374tll c374tlr (by decide +kernel) c374tll_closed c374tlr_closed
theorem c374trl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374trl.values = true := by
  decide +kernel
theorem c374trr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374trr.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c374trl c374trr (by decide +kernel) c374trl_closed c374trr_closed
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 517119257
noncomputable def c375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc30fcb0fdcff430e0fc4fcc03c43f000c00f0333303d
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c375t⟩
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  decide +kernel
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 520319257
noncomputable def c376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcc30fc830e03c4030333303d
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c376t⟩
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  decide +kernel
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 523519257
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3c80f1c3c703d3333ccc00c0c0cf033031
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30f30e3c3bf0e3fcbff2f3c83f2cfc830e
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 526719257
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f40f1c0f4ccc00c0cf03fc0fcc
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0c30ecff43320fc80c3
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 533119257
noncomputable def c379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c3f20c3b03d00c0ccc03c733d
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c379t⟩
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  decide +kernel
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 539519257
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf4fcc03c703d33c0ff000c0c303cc0ccc
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0c30e330c3c300c8332c3f43fdcff43f2
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 542719257
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333d03f4fcc03c703d33c0ff000c0c303cc0ccc
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0c003330c3c30cc83f20ff73fd00c830e
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 549119257
noncomputable def c382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0ccc30f0c3f2cff43320cfb0fd03c703d333003033c0ff03f303fd
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c382t⟩
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  decide +kernel
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 555519257
noncomputable def c383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc33cf83f20cfbf3e33c80f1c0f4ccc00c3c0cc0c7cf2
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c383t⟩
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  decide +kernel
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 558719257
noncomputable def c384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcc30fc833e03c4030333303d
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c384t⟩
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  decide +kernel
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 565119257
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc30fcb0fdcff433ec0f40f10fc4ccc00c00f03f3333d
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 568319257
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c3f20cfb03d00c0ccc03c733d
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 571519257
noncomputable def c387tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30f0c00c0c0cf033f0c
noncomputable def c387tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff733dc3f73f1ccc40f1c3c703d
noncomputable def c387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c387tll c387tlr
noncomputable def c387trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe0cf8f3efcf8ff233cbcf20fcbff2
noncomputable def c387trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc33f0fffef3f83fe3ff8cc3
noncomputable def c387tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c387trl c387trr
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c387t⟩
theorem c387tll_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tll.values = true := by
  decide +kernel
theorem c387tlr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tlr.values = true := by
  decide +kernel
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c387tll c387tlr (by decide +kernel) c387tll_closed c387tlr_closed
theorem c387trl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387trl.values = true := by
  decide +kernel
theorem c387trr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387trr.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c387trl c387trr (by decide +kernel) c387trl_closed c387trr_closed
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 574719257
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c703dccf4ccc00c0cf03fc0fcc
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0c33ecff43320fc80c3
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 1857919257
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0c30f0fcb0fdcff4cc30fc4fcc03c43f000c00f0333303d
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 4417919257
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3c80f1c3c703d3333ccc00c0c0cf033031
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fcc30c3f30f3fcbff2f3c83f2cfc8cc3
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 8257919257
noncomputable def c391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c3f2330f03d00c0ccc03c733d
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c391t⟩
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  decide +kernel
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 9537919257
noncomputable def c392tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30313333ccc00c4f0c00c0c0cf033f0c
noncomputable def c392tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333d30f7c3d0cf403dccc40f1c3c703d
noncomputable def c392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c392tll c392tlr
noncomputable def c392trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033fcbff2000fcf2fcf40f233c83f2
noncomputable def c392trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf0f330fcc30c3ff0f
noncomputable def c392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c392trl c392trr
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c392t⟩
theorem c392tll_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tll.values = true := by
  decide +kernel
theorem c392tlr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tlr.values = true := by
  decide +kernel
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c392tll c392tlr (by decide +kernel) c392tll_closed c392tlr_closed
theorem c392trl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392trl.values = true := by
  decide +kernel
theorem c392trr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392trr.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c392trl c392trr (by decide +kernel) c392trl_closed c392trr_closed
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 10817919257
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c703dccf4ccc00c0c303cc0fcc
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330c3c33f0c003cff40320fc8303
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 17217919257
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff30c3f2330c33f33c80f1c0f4ccc00c3c0cc0c7cf2
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 21057919257
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0c33f0fcb0fdcff4cc3c0f40f10fc4ccc00c00f03f3333d
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 22337919257
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3f2330f03d00c0ccc03c733d
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 8449919257
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff0f43f233cc0f100c030c333303d
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 9729919257
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3dc0f4c3d03c4331ccc70f1f333f0c3333c0c00c0c0c3c33031
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf33cfff203cfcf30fc8cf2f3cbf3dccf4f3d03c8ff2
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 21249919257
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfdc0f7c3d03f4fcc03c4ccc00c03f00f303f1
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc3f33fcccfffff43f20ff73fd3ff4cf3
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 22529919257
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3dc3f4cfd03c43f100c0ccc3f3303d
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcff333fc3ff0fc8cf3cff4ffdfff43f3
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 843519257
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c83f203f70fd00c80f1c3c4ccc00c0c30f33303d
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3f3cc3f3cfccccef33b00e3fcbff2f038cf3
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 859519257
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c0f733d03f4ccc00c0c303cc00f1
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccce33cc30e0038c0ef03bf0e
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 9857919257
noncomputable def c403tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313333cccc0c4f0c00c0c0cf033f0c
noncomputable def c403tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf7c3d0cf703d03c70f100f4c3d
noncomputable def c403tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c403tll c403tlr
noncomputable def c403trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccff2ffcbcf2fcf40f233c83f2
noncomputable def c403trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf0ff3ccc0ff03ff0f
noncomputable def c403tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c403trl c403trr
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c403t⟩
theorem c403tll_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tll.values = true := by
  decide +kernel
theorem c403tlr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tlr.values = true := by
  decide +kernel
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c403tll c403tlr (by decide +kernel) c403tll_closed c403tlr_closed
theorem c403trl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403trl.values = true := by
  decide +kernel
theorem c403trr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403trr.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c403trl c403trr (by decide +kernel) c403trl_closed c403trr_closed
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 22657919257
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f703dc3f40f100c0ccc3f303f1
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0ffcff33ff43f233cfc3f
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 1025919257
noncomputable def c405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcf3fdc3f43fd0fcb03d03c43f10f300300fc0ccc3f300fd
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c405t⟩
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  decide +kernel
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 1089919257
noncomputable def c406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f33fcc3f20ff73fd33cc3f1c0f4fcc00c0ccc03c70fd
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c406t⟩
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  decide +kernel
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 1163519257
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f703d03f4fcc00c0c3033300f1
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc0ce00c83f200383ce
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 1173119257
noncomputable def c408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcc3f2c3f73fd0f380f1c0f4ccc00c03303f3333d
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c408t⟩
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  decide +kernel
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 1176319257
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3d33cf4cff1003c4c3f1300f4f3cc3ff3030cc000c03f0c0f3300f31
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f33ffcc0cf30ff3830f30f3cc03f20ffcbcffdf33f7c3fd033c803ce
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 2) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 1179519257
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcc3f2cff43320f3b0fd03c703d333003033c0ff03f303fd
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 1205119257
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcc3f2c3f73fd0ff80f10fc4ccc00c03f03f3303d
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 1208319257
noncomputable def c412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3cff43f20ff83f1c0f4fcc00c0ccc03c70fd
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c412t⟩
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  decide +kernel
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 1214719257
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccff30fc83fe33cf03dc3f4fcc00c0ccc03c73fd
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 8897919257
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30f3c3f2c3f73fd33cc0f1c0f4ccc00c03303f3333d
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 10177919257
noncomputable def c415tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c7ccc3f33fcc3c33f0c00c0c0cf030ccc
noncomputable def c415tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d0cf733d3cf73f1ccc40f1c3c703d
noncomputable def c415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c415tll c415tlr
noncomputable def c415trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33fcbff203cfcf2cff40f233c83f2
noncomputable def c415trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cf0fccff3ffccccf
noncomputable def c415tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c415trl c415trr
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c415t⟩
theorem c415tll_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tll.values = true := by
  decide +kernel
theorem c415tlr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tlr.values = true := by
  decide +kernel
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c415tll c415tlr (by decide +kernel) c415tll_closed c415tlr_closed
theorem c415trl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415trl.values = true := by
  decide +kernel
theorem c415trr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415trr.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c415trl c415trr (by decide +kernel) c415trl_closed c415trr_closed
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 11457919257
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3f33fcc3f2cff433233cf0fd03c703d333003033c0ff03f303fd
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 21697919257
noncomputable def c417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30ffc3f2c3f73fd33cc0f10fc4ccc00c03f03f3303d
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c417t⟩
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  decide +kernel
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 22977919257
noncomputable def c418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc3ffcff43f233cc3f1c0f4fcc00c0ccc03c70fd
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c418t⟩
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  decide +kernel
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 24257919257
noncomputable def c419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff30fff3fd0fc8cf303c703d00c0ccc3f330fd
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c419t⟩
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  decide +kernel
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 4967277
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03b3f23fcbff203c70f100c0cccf3303f2
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 1288199277
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd00c40f1c3c4ccc00c0c303033ccc
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 2568199277
noncomputable def c422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd00c40f1c3c4ccc00c0c303033ccc
noncomputable def c422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c422t⟩
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tl.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tr.values = true := by
  decide +kernel
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 3848199277
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cd3333ccc00c0c303030031
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 7688199277
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc334cf103c70f1f3c4cccf330c3000c30303030031
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3800f0f3b3ce3f38ff2ffc83f203cb0f2cfcb00e
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 8968199277
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10334031c0c40f1f030ccc00c0c303033ccc
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e003f3f23fcbff233cbcf2c0c80f2c3c83f2
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 10248199277
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cd3333ccc00c0c303030031
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 14088199277
noncomputable def c427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd00c40f1c3c4ccc00c0c303033ccc
noncomputable def c427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c427t⟩
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tl.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tr.values = true := by
  decide +kernel
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 16648199277
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccd03c70f10334cccf333c3000c0c303030031
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fcff2ffcb00ec3c83f2c0c8c3203cb3f2
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 21768199277
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd00c40f1c3c4ccc00c0c303033ccc
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 23048199277
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd00c40f1c3c4ccc00c0c303033ccc
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 72239277
noncomputable def c431tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f30c0c3333cccc3c03f000c0c3003c33f0
noncomputable def c431tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc337ff100340cd0fc73f100c40f1c3c4ff1
noncomputable def c431tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c431tll c431tlr
noncomputable def c431trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc338ff2ffcb00ec3c83f2cf3703203cb3f2
noncomputable def c431trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030c0f3033c0c003cf38fceff3b003
noncomputable def c431tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c431trl c431trr
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c431t⟩
theorem c431tll_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tll.values = true := by
  decide +kernel
theorem c431tlr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tlr.values = true := by
  decide +kernel
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c431tll c431tlr (by decide +kernel) c431tll_closed c431tlr_closed
theorem c431trl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431trl.values = true := by
  decide +kernel
theorem c431trr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431trr.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c431trl c431trr (by decide +kernel) c431trl_closed c431trr_closed
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 136239277
noncomputable def c432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cdc0c80f1c3c40cd3333ccc00c0c303030031
noncomputable def c432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf033fcbff2c3c83f2cfcb00e
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c432t⟩
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tl.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tr.values = true := by
  decide +kernel
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 200239277
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cdc0c80f1c3c40cd3333ccc00c0c303030031
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf033fcbff2c3c83f2cfcb00e
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
