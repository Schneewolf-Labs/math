import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c296M : Machine 4 := unpackMachine4 4046693217
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff10ffc73ff133fc40ff1c3fc7cff1003c4c3f0f0fc003f0000c03030c0fc300f1
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033fc0cf0000cf3cefcf38c0030cf3b000e0c0380032003f700fdc00cb33ce
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 2) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 5326693217
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff10ffc73ff133fc40ff1c3fc7cff1003c4c3f0f0fc003f0000c03030c0fc300f1
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033fc0cf3000ff3ce0000f000fccf38300e0cf380032003f700fdc00c8f3ce
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 2) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 16846693217
noncomputable def c298tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc73ff133fc40ff1c3fc7cff1003c4c3f0f0fc003f0000c03030c0fc300f1
noncomputable def c298tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fff03fff3ceccf38f3ce3000c300ecc03b00fdfffc400fdc00c833ce
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c298t⟩
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tl.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tr.values = true := by
  decide +kernel
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 21966693217
noncomputable def c299tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f1f0fc000f1c03c703f0000c0303000fc0c3f0
noncomputable def c299tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff1c3fc4cff1f3fc7f3f10cfc733f13cfc40ff1
noncomputable def c299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c299tll c299tlr
noncomputable def c299trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ce0c03bf00e3c33b00fd3ffc7fff1003f70032
noncomputable def c299trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03ffc03f303fcc003ccf38f3cefcf3bc003
noncomputable def c299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c299trl c299trr
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c299t⟩
theorem c299tll_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tll.values = true := by
  decide +kernel
theorem c299tlr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tlr.values = true := by
  decide +kernel
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c299tll c299tlr (by decide +kernel) c299tll_closed c299tlr_closed
theorem c299trl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trl.values = true := by
  decide +kernel
theorem c299trr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trr.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c299trl c299trr (by decide +kernel) c299trl_closed c299trr_closed
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 2) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 24526693217
noncomputable def c300tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff1f0fc000f1c03c703f0000c0303000fc0c3f0
noncomputable def c300tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x32fffc400fdc03f73ff133fc7cff10ffc4fff1
noncomputable def c300tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200689) c300tll c300tlr
noncomputable def c300trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf38f3cefcf3bc0cec0038300e3033833ce
noncomputable def c300trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fffcf0f003f303ff33c33030fc0c30cf0cf3c3
noncomputable def c300tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c300trl c300trr
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c300t⟩
theorem c300tll_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tll.values = true := by
  decide +kernel
theorem c300tlr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tlr.values = true := by
  decide +kernel
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200689) c300tll c300tlr (by decide +kernel) c300tll_closed c300tlr_closed
theorem c300trl_closed : every (GhostNGram.checkLocal c300M c300S 2) c300trl.values = true := by
  decide +kernel
theorem c300trr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300trr.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c300trl c300trr (by decide +kernel) c300trl_closed c300trr_closed
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 2) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 1486701217
noncomputable def c301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fccec00cc0ec3f4032333bff1cfc4ff1c3c403030c00f10fc40fd
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c301t⟩
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  decide +kernel
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 2766701217
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdc3f4cfd00f4ff1ffc40fd0fc40f1c3c7c3000c0c3000c73f1
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc00cfceff3b00f3338c32303bffdcff4ffd00cbcce
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 4046701217
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fccec00cc0ec3f4032333bff1cfc4ff1c3c403030c00f10fc40fd
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 5326701217
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70f100c0c3003c43f1
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c003c00cccec3f4032303bcce
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 7886701217
noncomputable def c305tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xacbcaf000000003281000b2632f0005cc98cbc0000b7932f0005c818cbc0000ac632f00aad800cbc0000000006014838000180000a0632f0005cb18cbc0
noncomputable def c305tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x154065dfb4aa40000382015401d7684002b2efca9000ac65df9400049977950001795de5400032ef7950000cbbca040004aef2810000c65de54aa40003a9d
noncomputable def c305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98497153) c305tll c305tlr
noncomputable def c305trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x56e0000183c058019793f000b795e0f8aad80038560154000100c05cb19783e000b265e0f805c819783e000acbbe0f8002819783e000ac65e0f805cc99783e
noncomputable def c305trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2e61793197c05832f265f0161263197cb98498c65f0161793197cb98018c65f0160c63197cb98000c65f0161265e4fc058000c65f0160063197cb98318c65f
noncomputable def c305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23674321215) c305trl c305trr
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5e57932ec65c0cbb2f265df79324c6318c031800300018000), (unpackWindows 6 3 5 0xaad80b9015455200028000), c305t⟩
theorem c305tll_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tll.values = true := by
  decide +kernel
theorem c305tlr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tlr.values = true := by
  decide +kernel
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98497153) c305tll c305tlr (by decide +kernel) c305tll_closed c305tlr_closed
theorem c305trl_closed : every (GhostNGram.checkLocal c305M c305S 2) c305trl.values = true := by
  decide +kernel
theorem c305trr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305trr.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23674321215) c305trl c305trr (by decide +kernel) c305trl_closed c305trr_closed
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 2) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 10446701217
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff4cfdf3f40fd3fc7ff1c3f43f103c70f1f3c003030c3c30ffc33f1
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f00fc33ffcef338fcec00cc0e3ccbf3230c8ffdfff4032f0c8cce
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 11726701217
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdcfc4ff1ffc70f100c0c3003c43f1
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc00cc03f00ccce00cb032303bcce
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 14286701217
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffccec00cc0ec3f4032333bff1cfc4ff1c3c403030c00f10fc40fd
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 15566701217
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdc3f4cfd30f4ff1ffc40fd0fc40f1c3c7c3000c0c3030c73f1
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc00cfceff3b03f333bc32303bffdcff4ffd00cbcce
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 16846701217
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdc3f7ff103f4cfdcfc70f10fc7c3000c0c3003c4ff1
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff0033f3bfcec0fcc0e33380323ff7ffd30cbcce
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 18126701217
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdcfc4ff1ffc70f100c0c3003c43f1
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff003300ccce00cb032303bcce
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 20686701217
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd3fc43f1cfc7ff103c4ff0ffc0cf000c0c30f3c30f1
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff0033f3bfcec0fcc0e333bffdcff4ffd00cbcce
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 21966701217
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1f3c43f1cfc70f100c0c3003c4cf1
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bccec00cc0e03f70fd00cbc0e
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 24526701217
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4ff1ffc40fdc3c43f100c0c3003c73f1
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc00ccc3f30fccec038c0e3338003
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 206709237
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fff2303b3f200c83f23fc80fd03c70f1333003030c300cf3330fd
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 206709277
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f7ccc00c0c3033300f1
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc0e000fff20fcb3f23fcb00e
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 206709377
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80fdc3f4032f3300f100c0c3033330f1
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30c003c00c0c30c3b30e3fc800e3038f0e
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 206709477
noncomputable def c318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cc0ef038ff20fcb3f2ffcb0fdc3c40fdf3f003030c0cfc03c4032
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c318t⟩
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  decide +kernel
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 1486717217
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0cfc3c00c0cec3383c300c80fdc3f40f100c0c30c3c4c0e
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 2766717217
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80fdc3f4cfd00c40f100c0c30f0c30f1
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3cfc3003c3cfc00c3c330380cec33b3c3
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 4046717217
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0cfc3c00c0cec3383c300c80fdc3f40f100c0c30c3c4c0e
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 5326717217
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c33f0f003c3380030f0cc0ec3f4032c3c403030c00f103f40ce
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 7886717217
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbcf103f70fd03c70f100c303030c0cf1
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0cfc3ff0f003f0380cec3383c3
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 10446717217
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c33f0f003033b0ce0f0f032c3f4032c3c403030c00f103f4c0e
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 11726717217
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c33f0f003c3380030f0cc0ec3f4032c3c403030c00f103f40ce
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 14286717217
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0cfc3c00c0cec3383c300c80fdc3f40f100c0c30c3c4c0e
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 15566717217
noncomputable def c327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcbc32c3f4cfdf3f40f1c3c7c3000c0c3030c40fd
noncomputable def c327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff00fc3ffcfff3c33f0f003033b0ce0f0ffc3
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c327t⟩
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tl.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tr.values = true := by
  decide +kernel
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 16846717217
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32303b0fd33f403203c70f100c0c30f0c00fd
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc03fc0fc3ff0f0f3c3c338ccec00cfc3
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 18126717217
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cb0fd00cb0f100c0c3003c40fd
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c33f0cc03033b0cec00c3c3
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 20686717217
noncomputable def c330tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f0cc3c003f0c0fc300f0000c03030003c030f0
noncomputable def c330tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10ffc33ff03ffc30ff0ccfc0f3f003fc0cff0
noncomputable def c330tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c330tlll c330tllr
noncomputable def c330tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfd33fc43ff1cffc40ff100fc703f130fc70ff1
noncomputable def c330tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003233ff43ffdcfff40ffd00ff703fd30ff70ffd
noncomputable def c330tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c330tlrl c330tlrr
noncomputable def c330tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c330tll c330tlr
noncomputable def c330trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333cec0f38c3ce0cf3b30ce0033b00ce0c33803ce
noncomputable def c330trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303c33ff38c00300f0c3fce03f3b0fce33f3b3fce
noncomputable def c330trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c330trll c330trlr
noncomputable def c330trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ff000fcc03f003fc3fc303f0f0fc333f0f3fc3
noncomputable def c330trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfff03fff0fff33ffcc3fff03fc03ffc0fffc3ff
noncomputable def c330trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49407) c330trrl c330trrr
noncomputable def c330tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50115) c330trl c330trr
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c330t⟩
theorem c330tlll_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tlll.values = true := by
  decide +kernel
theorem c330tllr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tllr.values = true := by
  decide +kernel
theorem c330tll_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c330tlll c330tllr (by decide +kernel) c330tlll_closed c330tllr_closed
theorem c330tlrl_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tlrl.values = true := by
  decide +kernel
theorem c330tlrr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tlrr.values = true := by
  decide +kernel
theorem c330tlr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c330tlrl c330tlrr (by decide +kernel) c330tlrl_closed c330tlrr_closed
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c330tll c330tlr (by decide +kernel) c330tll_closed c330tlr_closed
theorem c330trll_closed : every (GhostNGram.checkLocal c330M c330S 2) c330trll.values = true := by
  decide +kernel
theorem c330trlr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330trlr.values = true := by
  decide +kernel
theorem c330trl_closed : every (GhostNGram.checkLocal c330M c330S 2) c330trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c330trll c330trlr (by decide +kernel) c330trll_closed c330trlr_closed
theorem c330trrl_closed : every (GhostNGram.checkLocal c330M c330S 2) c330trrl.values = true := by
  decide +kernel
theorem c330trrr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330trrr.values = true := by
  decide +kernel
theorem c330trr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49407) c330trrl c330trrr (by decide +kernel) c330trrl_closed c330trrr_closed
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50115) c330trl c330trr (by decide +kernel) c330trl_closed c330trr_closed
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 2) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 21966717217
noncomputable def c331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0cfc3c00c0cec3383c300c80fdc3f40f100c0c30c3c4c0e
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c331t⟩
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  decide +kernel
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 24526717217
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ec3f4032003b0f100c0c3003c40fd
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0f3c33f0c0c3c338003c00f0c3
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 1487365217
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300ff33b003303bff100c8ccecfc70f10fc70f000c00f003c4ff1
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 2767365237
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc403103c70f100300cc00c00f0c3c30cc
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec00cc323fc7ff100c8c0e
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 2767365277
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f103330cc00c00f0c3c0031
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fcce000f0030038c0effc403230c8cce
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 2767365297
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f103330cc00c00f0c3c0031
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff33b003003cc0effc403230c8cce
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 2767365337
noncomputable def c337tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03330031303c3c0f000333c330003c30330000c0033030cc300f0
noncomputable def c337tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f1c0fc73cf13f3c7fcf1333c7ccf1c03c40cf1c33c43cf1
noncomputable def c337tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c337tll c337tlr
noncomputable def c337trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3b330e0c0cb000e0c03bf3f1000cb33f1f0fc433f13cfc70032
noncomputable def c337trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00ff003cc0033030fc0c33c33bf0cefcc3830cecc3380003
noncomputable def c337tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c337trl c337trr
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c337t⟩
theorem c337tll_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tll.values = true := by
  decide +kernel
theorem c337tlr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tlr.values = true := by
  decide +kernel
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c337tll c337tlr (by decide +kernel) c337tll_closed c337tlr_closed
theorem c337trl_closed : every (GhostNGram.checkLocal c337M c337S 2) c337trl.values = true := by
  decide +kernel
theorem c337trr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337trr.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c337trl c337trr (by decide +kernel) c337trl_closed c337trr_closed
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 2) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 2767365477
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c40fc00c00f0c3c30fc
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec00cc323fc7ff100c8c0e
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 2767365497
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc703103c70f103f30fc00c00f0c3c0031
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303fccec00f00f30c8c0e3fc7ff100c8cce
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 2767365557
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c40fc00c00f0c3c30fc
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec00cc323fc7ff100c8c0e
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 2767365597
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff100cb3f1c3c43f13fc70fc00c70f000c00f003f00f1
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00fcf0cfc3ff0fccec00f0ce30380ce33383c3
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 4047365217
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300ff33b003303bff100c8ccecfc70f10fc70f000c00f003c4ff1
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 5327365217
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03c003c00ccce00c8c0ef338ff10fc73f103c403003c30f0c3c7ff1
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 7887429217
noncomputable def c344tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f130fc000f1333c0c0f0033c003f03ccc0fc300ccc0f030000c030300f0c000f0
noncomputable def c344tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cb00f200cc80c32c30cb0332000c80ccd0f33400cd03fc43ff10c3370032
noncomputable def c344tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c344tll c344tlr
noncomputable def c344trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc030000cc0030cf383cce3f338f3ce0c3383c0e00c38300ec33c8000e03038f0ce
noncomputable def c344trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3333fcccf3033cc30ff0c3fc0cf3303cc00ff003c00c300c0cc3030330fcc0f
noncomputable def c344tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52227) c344trl c344trr
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c344t⟩
theorem c344tll_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tll.values = true := by
  decide +kernel
theorem c344tlr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tlr.values = true := by
  decide +kernel
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c344tll c344tlr (by decide +kernel) c344tll_closed c344tlr_closed
theorem c344trl_closed : every (GhostNGram.checkLocal c344M c344S 2) c344trl.values = true := by
  decide +kernel
theorem c344trr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344trr.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52227) c344trl c344trr (by decide +kernel) c344trl_closed c344trr_closed
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 2) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 7887437217
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0ccb0032c30c830cd0cfc43ff10f334c3f0303c0ccf03f0c000303c0c00c303ccc000f1
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cccff0c3fc0cff303cc303f003c030f3000cfcce3cf383c0ec33c8300e3c338cc03
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 2) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 7887509217
noncomputable def c346tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x4ab0ab800005955b2aa800005dd5b2aa800005955bbaa8000aa00007ca0000b700012aa8000000000018000000955a718000000dd5a71802ab9700012aa8
noncomputable def c346tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x1548000003820155c000f9ba900005002556dd0155c002556dd00000ab65569500000ab775695000000000328100000ab4e3281000009561528100005000f9ba9
noncomputable def c346tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 751559147289840) c346tll c346tlr
noncomputable def c346trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x2ab97000075660000504ab05560155c00012556000b70000756600005955a750e00005dd5a750e000006caad382000006eead382000050000050e0000004aad716
noncomputable def c346trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x2ab8a00000e4b000aa6eead91f0000e00255837000aa00255e43000aa04aad91f000aa00000403016ea0000091f572ea0000091f000aa6caad91f
noncomputable def c346tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 730222747122) c346trl c346trr
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1532014834484098) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 5 0x955bbab775ab65500255dd5b2955b20001204ab06eead6caad04aaddd5a7955a70000700000), (unpackWindows 7 4 5 0x155c2ab97000b72ab8a000aa0000500000), c346t⟩
theorem c346tll_closed : every (GhostNGram.checkLocal c346M c346S 3) c346tll.values = true := by
  decide +kernel
theorem c346tlr_closed : every (GhostNGram.checkLocal c346M c346S 3) c346tlr.values = true := by
  decide +kernel
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 3) c346tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 751559147289840) c346tll c346tlr (by decide +kernel) c346tll_closed c346tlr_closed
theorem c346trl_closed : every (GhostNGram.checkLocal c346M c346S 3) c346trl.values = true := by
  decide +kernel
theorem c346trr_closed : every (GhostNGram.checkLocal c346M c346S 3) c346trr.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 3) c346tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 730222747122) c346trl c346trr (by decide +kernel) c346trl_closed c346trr_closed
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 3) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1532014834484098) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 7887517217
noncomputable def c347tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x74a5cf7db8001d28001f6e00a74a0007db8014a80050c5d20a7595cf5172800020f40c5d2052a03d43174829d6400145ca001590005172801d6400145ca0014a0001db200000000000c0000005cf403000001573d05ca007595cf51728
noncomputable def c347tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x14a50c5dd8100074f5173d94529d3d45cf650007405173d94529d3df6d9290001405173d94529d0145cf6514a7407db64a400050076d9290007407db64a400003d05cf15000000003140400003d00c5010000103177484001d3df6d929
noncomputable def c347tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 183937829165952) c347tll c347tlr
noncomputable def c347trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x7595cf7ca6e01d64001f29b8a7590007ca6e14a74f50c2978001d3d030a5e14a74050c297801590001ca6e74a8000007d4852a03d45d23e74a8145cf7d0800083d05d23e000140000283800055cf40a0e14a80051748f9d2a05173df52
noncomputable def c347trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1d64a5173d47f0052945cf41ddd64a0000147f2a04973d4317c02125cf40c5f2a0480014317c00005173d07729d2973d480cc074a5cf4203329d28001480cc00005173d017005280000200c00004173c803159280000507c014a5173e043
noncomputable def c347tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 184002253671022) c347trl c347trr
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90744069031682) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 6 0x5cf7c001f3d45c05173d05d73d40005173d05173cf50c01430f40c0001c0000), (unpackWindows 12 3 6 0x14a80529d00074a75901d64015929d28074a005280008000140000), c347t⟩
theorem c347tll_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tll.values = true := by
  decide +kernel
theorem c347tlr_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tlr.values = true := by
  decide +kernel
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 183937829165952) c347tll c347tlr (by decide +kernel) c347tll_closed c347tlr_closed
theorem c347trl_closed : every (GhostNGram.checkLocal c347M c347S 2) c347trl.values = true := by
  decide +kernel
theorem c347trr_closed : every (GhostNGram.checkLocal c347M c347S 2) c347trr.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 184002253671022) c347trl c347trr (by decide +kernel) c347trl_closed c347trr_closed
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 2) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90744069031682) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 9167365237
noncomputable def c348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4c31f0c40f1c030ccc00c00f0c3c3ccc
noncomputable def c348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cccef33b00300cbc32cfc4ff1ffc4c0e
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c348t⟩
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tl.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tr.values = true := by
  decide +kernel
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 9167365277
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc7c3103c70f13333ccc00c00f0c3c0c31
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fcce000f003c038c0effc4032f0c8cce
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 9167365297
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7c3103c70f13333ccc00c00f0c3c0c31
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec00fc323fc7ff100c8c0e
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 9167365337
noncomputable def c351tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcc3c0c4fccc0fc30f0cc3cf30cff003030ccf0000c0c0f030fc0330c
noncomputable def c351tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcccb0f32c30cbfc32c0cc83ff1c00c800f13ccc4ff310cfc7f032
noncomputable def c351tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c351tll c351tlr
noncomputable def c351trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcce3cf383c0efffc8300e3c33b03f2fcfcb0cf2c03cbf0f2ff3cb0ff2
noncomputable def c351trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f3fcfcff3c3fc0cff333fc00ff303cc3033000ccc0333c0fc30f
noncomputable def c351tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c351trl c351trr
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c351t⟩
theorem c351tll_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tll.values = true := by
  decide +kernel
theorem c351tlr_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tlr.values = true := by
  decide +kernel
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c351tll c351tlr (by decide +kernel) c351tll_closed c351tlr_closed
theorem c351trl_closed : every (GhostNGram.checkLocal c351M c351S 2) c351trl.values = true := by
  decide +kernel
theorem c351trr_closed : every (GhostNGram.checkLocal c351M c351S 2) c351trr.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c351trl c351trr (by decide +kernel) c351trl_closed c351trr_closed
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 2) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 9167365377
noncomputable def c352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc4032cfc70f10fc4ff1f0c7ccc30c70f000c00f033300f1
noncomputable def c352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3c03f003f338003030cf0efc3830e0038c0ecc38cce
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c352t⟩
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tl.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tr.values = true := by
  decide +kernel
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 9167365477
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7c3103c70f133f3cfc00c00f0c3c0c31
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cccef33b003f0c8c0e3fc7ff100cbc0e
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 9167365537
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f103fc43f313c0c43331003c433fc03ff00ff0000c0c0f03c3f03ffc
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3fc00f0ff38c0033033c300e3c338f3f2fc0c8f0f23ffc833ce
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 2) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 9167365577
noncomputable def c355tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c40ffc0fff0f0fc000c0c0f003fc033fc
noncomputable def c355tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3cb0032fc0c833f103cc43f31003c40ff1
noncomputable def c355tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c355tll c355tlr
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f3cc3cf03f3cc0cf3000fc00f00f3c0fce3c33833ce3ffc8f3f203fc83ff20c0383fce
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c355t⟩
theorem c355tll_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tll.values = true := by
  decide +kernel
theorem c355tlr_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tlr.values = true := by
  decide +kernel
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c355tll c355tlr (by decide +kernel) c355tll_closed c355tlr_closed
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 2) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 10447365237
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c70cc3333ccc003300c00c00f0c3c00cc
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03cc0e333bcce00c8c32cfc4ff1ffc7c32
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 10447365277
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff103c70f10fc70cc33330f000c00f00333ccc
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03cccef338003003b00e00c8c32f0c8c0e
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 10447365297
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x32003c403f10cfc400cc000c000f0303c030cc
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00f3000c000f3003c30ce0c0c8f0320c038f0ce
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 2) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 10447365337
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0ccb0c323f0cb00320cfc43ff13c0c83ccc00c3030cc333c00030030c0c0f030fc000f1
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cccff0c3fc0cff003ccc0330c0fcc0f3cf38f0ce3f338300ec03cb0cf20f038c003
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 2) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 10447365377
noncomputable def c360tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff100fc433f10f33030cc0333000f130fc0ccf000fc0c0f0000c000f0033c000cc
noncomputable def c360tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cb00f20ccc80332c0cc8f3320f0c80c32c30c83032000cb00323c0c8fc32
noncomputable def c360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c360tll c360tlr
noncomputable def c360trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc030000cc0030cf383cce3f338f3ce0c3383c0e00c38300ec33c8000e03038f0ce
noncomputable def c360trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3333fcccf3033cc30ff0c3fc0cf3303cc00ff003c00c300c0cc3030330fcc0f
noncomputable def c360tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52227) c360trl c360trr
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c360t⟩
theorem c360tll_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tll.values = true := by
  decide +kernel
theorem c360tlr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tlr.values = true := by
  decide +kernel
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c360tll c360tlr (by decide +kernel) c360tll_closed c360tlr_closed
theorem c360trl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360trl.values = true := by
  decide +kernel
theorem c360trr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360trr.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52227) c360trl c360trr (by decide +kernel) c360trl_closed c360trr_closed
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 2) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 10447365397
noncomputable def c361tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f10cfc43ccc0c3300ccc003c403f030fc0c0f0000c000f0333c000cc
noncomputable def c361tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc800f23f0cb03320ccc80c32c30c830320ffc700323c0c83c32
noncomputable def c361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c361tll c361tlr
noncomputable def c361trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3000ccc033f33833ce3cf3830ce3c338300e033cb0cf20f0383cce
noncomputable def c361trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3333fcccff0c3cc0cff033fcc0f00c3fc00f30c0cc00f3303cc30f
noncomputable def c361tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 771) c361trl c361trr
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c361t⟩
theorem c361tll_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tll.values = true := by
  decide +kernel
theorem c361tlr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tlr.values = true := by
  decide +kernel
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c361tll c361tlr (by decide +kernel) c361tll_closed c361tlr_closed
theorem c361trl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361trl.values = true := by
  decide +kernel
theorem c361trr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361trr.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 771) c361trl c361trr (by decide +kernel) c361trl_closed c361trr_closed
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 2) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 10447365477
noncomputable def c362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc7cfc03c70f103f30fc00c00f0c3c0cfc
noncomputable def c362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cccef33b003f0c8c0effc403230cbc0e
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c362t⟩
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tl.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tr.values = true := by
  decide +kernel
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 10447365497
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f103c70f1cfc70fc33f30f000c00f003f3cfc
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03f003f338003c03cc0ef03800e30cbc32c038cce
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 10447365537
noncomputable def c364tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf10cfc43cfc0c3f00cfc00ff0c3f003fc0ccf0000c0c0f000fc0cff0
noncomputable def c364tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccb00f23cccb0f320fcc8fc32c0cc8f0320ffc70032c30c83332
noncomputable def c364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c364tll c364tlr
noncomputable def c364trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc0330c0cffce3cf383fce3000cf0ce3f338300ec0fcb0ff20f03833ce
noncomputable def c364trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f3fcfcff333cc3cff0f3cc0cff033fc30ff003fcc0ff3c3ccccf
noncomputable def c364tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52995) c364trl c364trr
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199922) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c364t⟩
theorem c364tll_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tll.values = true := by
  decide +kernel
theorem c364tlr_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tlr.values = true := by
  decide +kernel
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c364tll c364tlr (by decide +kernel) c364tll_closed c364tlr_closed
theorem c364trl_closed : every (GhostNGram.checkLocal c364M c364S 2) c364trl.values = true := by
  decide +kernel
theorem c364trr_closed : every (GhostNGram.checkLocal c364M c364S 2) c364trr.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52995) c364trl c364trr (by decide +kernel) c364trl_closed c364trr_closed
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 2) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199922) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 10447365577
noncomputable def c365tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc433f103fc400f1033f03cfc00fc400fc03fc0cff0333c00030303c00cf030fc030fc
noncomputable def c365tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0fcb0cf200fc8ff32c3cc83f32c03c8333200ccb03320f0c830323c0cb0c323f0c8f332
noncomputable def c365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c365tll c365tlr
noncomputable def c365trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3003cc30333c0cc0030ff38ffce3300c33ce3f33803ce3c338300e0f03830ce0f338f3ce
noncomputable def c365trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3f3fc3cf33f3fcccf0333ccccf30f3cc0cff3c3c00cff0c3ccc0ff303cc30f33c3fc0cf
noncomputable def c365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245775) c365trl c365trr
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200690) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c365t⟩
theorem c365tll_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tll.values = true := by
  decide +kernel
theorem c365tlr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tlr.values = true := by
  decide +kernel
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c365tll c365tlr (by decide +kernel) c365tll_closed c365tlr_closed
theorem c365trl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365trl.values = true := by
  decide +kernel
theorem c365trr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365trr.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245775) c365trl c365trr (by decide +kernel) c365trl_closed c365trr_closed
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 2) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200690) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
