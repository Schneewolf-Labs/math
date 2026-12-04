import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part000
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part000

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part001
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part001

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part002
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part002

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part003
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part003

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part004
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part004

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part005
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part005

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part007
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part007

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part008
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part008

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part009
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part009

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part010
noncomputable def c0M : Machine 4 := unpackMachine4 25025545247
noncomputable def c0tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c00403dc0f7c0c0000c003030001
noncomputable def c0tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcf300ff0f300cf03303cccf3
noncomputable def c0t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c0tl c0tr
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c0t⟩
theorem c0tl_closed : every (GhostNGram.checkLocal c0M c0S 1) c0tl.values = true := by
  decide +kernel
theorem c0tr_closed : every (GhostNGram.checkLocal c0M c0S 1) c0tr.values = true := by
  decide +kernel
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c0tl c0tr (by decide +kernel) c0tl_closed c0tr_closed
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 18667177207
noncomputable def c1tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x8ffdfff7cfd03f4cfd0ff4c3d0f0403d00040003003c000307c3d
noncomputable def c1tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fcc33fff8033f0cc3fe33fbcfef0fbc0200f8c3e03f8ffe
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1t⟩
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tl.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tr.values = true := by
  decide +kernel
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 21227177207
noncomputable def c2tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d0008301030403d0300cc00000c003c00001
noncomputable def c2tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0330ccc03f330803e0c08f02030833e
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2t⟩
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tl.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tr.values = true := by
  decide +kernel
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 2030377207
noncomputable def c3tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d30040c10f07c0000030003000001
noncomputable def c3tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03330cc03e03f4002c0080fe
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3t⟩
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tl.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tr.values = true := by
  decide +kernel
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 3310377207
noncomputable def c4tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0403d33043c1cf070010307c000000c0000070c1
noncomputable def c4tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc0fc3f8033c0cc03ec0fb0fd30f40fd00080fe
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4t⟩
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tl.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tr.values = true := by
  decide +kernel
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 4590377207
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c03330cc03e000b00203f8c3d0f0403d00040003003c0003040fd
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 5870377207
noncomputable def c6tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0403d33043c1cf070010307c000000c0000070c1
noncomputable def c6tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc0fc3f8033c0cc03ec0fb0fd30f40fd00080fe
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c6t⟩
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tl.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tr.values = true := by
  decide +kernel
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 9710377207
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f00ccc3300f80fd00080fe00f40c10f07c000000c000004c3d
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 10990377207
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f00ccc3300f80fd00080fe00f40c10f07c000000c000004c3d
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 12270377207
noncomputable def c9t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303cc33003c0fe000803e00ccc3d0f0403d00040003003c0003040fd
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c9t⟩
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  decide +kernel
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 14830377207
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f00ccc3300f80fd00080fe00f40c10f07c000000c000004c3d
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 16110377207
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f7c3d00f4c3d03f7c010307c000000c0000043c1
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffc3300ccc3330fc03e03f80023ff7ffdc0083fe
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 17390377207
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc03330cc03e000bc0203f8c3d0f0403d00040003003c0003040fd
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 18670377207
noncomputable def c13tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff4ffd33f7c3d03f7cfd00f40c10f07c000000c000004c3d
noncomputable def c13tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3fc03330cc0fe000803e0ffbc33
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c13t⟩
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  decide +kernel
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 22510377207
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f00ccc3300f80fd00080fe00f40c10f07c000000c000004c3d
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 23790377207
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f00ccc3300f80fd00080fe00f40c10f07c000000c000004c3d
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 766377287
noncomputable def c16tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1f0300010000c003033001
noncomputable def c16tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf3c0f8033c0f400200fb033
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c16t⟩
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tl.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tr.values = true := by
  decide +kernel
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 10945593227
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x13004c0cc303cc03c333003c00c000003000f003f00
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033cc33c3080333ccf0020c08f3d00f4c3d000b302
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 23745593227
noncomputable def c18tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc300f00fc03c0000030003003300
noncomputable def c18tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3004f0c0007fc0f3033c03f00c0c
noncomputable def c18tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3264) c18tll c18tlr
noncomputable def c18trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0b0020c08f3d00f4c3d0cf4002
noncomputable def c18trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3303ccc330f0b3c200cc333
noncomputable def c18tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c18trl c18trr
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c18t⟩
theorem c18tll_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tll.values = true := by
  decide +kernel
theorem c18tlr_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tlr.values = true := by
  decide +kernel
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3264) c18tll c18tlr (by decide +kernel) c18tll_closed c18tlr_closed
theorem c18trl_closed : every (GhostNGram.checkLocal c18M c18S 1) c18trl.values = true := by
  decide +kernel
theorem c18trr_closed : every (GhostNGram.checkLocal c18M c18S 1) c18trr.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c18trl c18trr (by decide +kernel) c18trl_closed c18trr_closed
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 705593247
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c3cccf3c0cc00200cc0f300f4001c004c0c0000c00f03303d
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 8385593267
noncomputable def c20tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x100f7cc03030f0c0c00f000000c00f003f00
noncomputable def c20tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3033c03330ccf330c0b3023cf4002c00b0c2
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c20t⟩
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tl.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tr.values = true := by
  decide +kernel
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 9665593267
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3d30f40013030f0c0c07f003303c000000c003c03cc0
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033c33300ccc333ccf302030b0023cf40020c0b0c2
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 10945593267
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d30f4c0c3c300013c03f000000c00f003cc0
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc333ccc0f3cc0b0c2000b0020c08033
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 12225593267
noncomputable def c23tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3d3030f0c0007f003303c000000c003c03cc0
noncomputable def c23tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0cf30cc3333ccf302c30b0023cf40020c08033
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c23t⟩
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tl.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tr.values = true := by
  decide +kernel
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 21185593267
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f430100f4f0cff00c0c00043c03303cc03c000003003c00fc00fc0
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3ccc0f330cf3c200cc333c30b302030b0023cf40020c083c2
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 23745593267
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf4c3d3c33fc03030001f303f003303c000000c003c00fc0
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0ff0ccc03330ccf330f0b302c30b0023cf40020c0b3c2
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 705593287
noncomputable def c26t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c3cccf3c0cc00200cc0f300f4001c004c0c0000c00f03303d
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 10945593427
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3cc030f0f000000c00f003f00
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03303cc00200f4c3d3cf4302
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 23745593427
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c3cf3cc03f03fc03c03f000000c00f000cc0
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc3c200cc3333cf400200f4c3d0cf4302
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 12225593447
noncomputable def c29tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcc00cc03f300fc3003c00000003000fc003fc00
noncomputable def c29tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f4003d3c0f4fc010f0f000013c004f301
noncomputable def c29tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c29tll c29tlr
noncomputable def c29trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf330bc302f03080c023ccf40002f000bcc02
noncomputable def c29trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c030f0c33cf3333c0cc0c333f0cc00f3
noncomputable def c29tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c29trl c29trr
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64573) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c29t⟩
theorem c29tll_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tll.values = true := by
  decide +kernel
theorem c29tlr_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tlr.values = true := by
  decide +kernel
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c29tll c29tlr (by decide +kernel) c29tll_closed c29tlr_closed
theorem c29trl_closed : every (GhostNGram.checkLocal c29M c29S 2) c29trl.values = true := by
  decide +kernel
theorem c29trr_closed : every (GhostNGram.checkLocal c29M c29S 2) c29trr.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c29trl c29trr (by decide +kernel) c29trl_closed c29trr_closed
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 2) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64573) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 22465593447
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f403fd3c004003d3c0f433fc0fff3f0000000030000c0f00001
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffc00f303fcc30fff0008003303ff4fffd00008f033
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 2) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 25025593447
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfdfff4c3df00403df0f4cfc3ff3c000000c0030f0001
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc0f30fccc33c008033f0cc0ff
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 8385593467
noncomputable def c32t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c033300bc0203cc00100f403c0000c0030f0002
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c32t⟩
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  decide +kernel
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 9665593467
noncomputable def c33t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303fc0200cc0f3000403d0000c0030f0002
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c33t⟩
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  decide +kernel
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 12225593467
noncomputable def c34t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc0200cc0f3000403d0000c0030f0002
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c34t⟩
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  decide +kernel
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 14958377207
noncomputable def c35tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0f0403d30f40010000c00f0000c1
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3300fc0fe300bc0200f8033
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c35t⟩
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 14919993207
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ec0f4002300b0010000c00000403d
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcf300ff0f300cf03303cccf3
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 14926393207
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ec0f4002300b0010000c00000403d
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcf300ff0f300cf03303cccf3
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 22628769207
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d0008301030403d0300cc00000c003c00001
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0330ccc03f330803e0c08f02030833e
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 22628785207
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300803d0cf400233000010000c003c000c1
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f00cc33300fc03e3c080c2330833e
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 22631889207
noncomputable def c40tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc013c00001c00430000030003003300
noncomputable def c40tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203370cd000800d03070c1330700d
noncomputable def c40tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c40tll c40tlr
noncomputable def c40trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ec30bcc200f8f02f008302cc0bf02
noncomputable def c40trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f00ff03f30fcc33ccf8033c0ccf33
noncomputable def c40tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c40trl c40trr
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c40t⟩
theorem c40tll_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tll.values = true := by
  decide +kernel
theorem c40tlr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tlr.values = true := by
  decide +kernel
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c40tll c40tlr (by decide +kernel) c40tll_closed c40tlr_closed
theorem c40trl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40trl.values = true := by
  decide +kernel
theorem c40trr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40trr.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c40trl c40trr (by decide +kernel) c40trl_closed c40trr_closed
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 22638289207
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33023f00803020300830023c0083c020333400c1003340001000000300030040002
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fc333f0c0fc3333000fc0c3f030cc00330c0cc003e3c308fcc2030f83c33
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62210) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 2) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62210) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 25156641247
noncomputable def c42tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300083001cc0040002f0030000100000c000300330001
noncomputable def c42tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cff0ce000cf00330c33b30ce3c008300ecc038f0ce
noncomputable def c42tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c42tll c42tlr
noncomputable def c42trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfccc3f3f0fcc33f3f03cc03f3003cf00f3303cf03f3
noncomputable def c42trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ff003ff00ff303fc303ffcfcc003fc00ff303f
noncomputable def c42tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c42trl c42trr
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c42t⟩
theorem c42tll_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tll.values = true := by
  decide +kernel
theorem c42tlr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tlr.values = true := by
  decide +kernel
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c42tll c42tlr (by decide +kernel) c42tll_closed c42tlr_closed
theorem c42trl_closed : every (GhostNGram.checkLocal c42M c42S 2) c42trl.values = true := by
  decide +kernel
theorem c42trr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42trr.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c42trl c42trr (by decide +kernel) c42trl_closed c42trr_closed
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 2) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 25156641447
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0ce0c338f0ce3c008c0020c008300ecc00400010c004c03c00000c000f00f00002
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303ffc0ffcc0fc003f0c0fc00ff3cfcc33f3ccfcc00f30c0cf303300fcff3f3
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 2) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 2) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 2) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 25159841207
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff3cc03fc3cf03303cccf3f038c02303b00100000010008033
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 25188657207
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef034002300b0010003c000004c0d
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcf300ff0f300cf03303cccf3
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 25188673207
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef034002300b0010003c000004c0d
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcf300ff0f300cf03303cccf3
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 25188697207
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf300fcc0230f80330034c0d0003c000004002
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 25188705207
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf300fcc3e300803e00cc00d3037c000000c000004002
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 25188713207
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3e00cc0f330340020003c000004c02
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 21604745207
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d0008301030403d0300cc00000c003c00001
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0330ccc03f330803e0c08f02030833e
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 24164745207
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300803d0cf400233000010000c003c000c1
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f00cc33300fc03e3c080c2330833e
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 1124769207
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3040010c040c00000c003c00cc0
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc33e00cc0c20cf40020c0803e
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 1124785207
noncomputable def c53t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3330cf803303080020c0803e00f40010304f000000c00330033d
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 1124793227
noncomputable def c54tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccf300ccc330ccc003300c00030003000c0c
noncomputable def c54tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf43c1cf04fc103070c100070013004cc1
noncomputable def c54tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c54tll c54tlr
noncomputable def c54trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f803ec0f80fecff400203f70fd0ff7002
noncomputable def c54trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcccf30fcf3f330cc0f3cff8033c0cf0f3
noncomputable def c54tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c54trl c54trr
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c54t⟩
theorem c54tll_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tll.values = true := by
  decide +kernel
theorem c54tlr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tlr.values = true := by
  decide +kernel
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c54tll c54tlr (by decide +kernel) c54tll_closed c54tlr_closed
theorem c54trl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54trl.values = true := by
  decide +kernel
theorem c54trr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54trr.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c54trl c54trr (by decide +kernel) c54trl_closed c54trr_closed
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 1124793247
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f403dc0f73c133043c13f040c1000700133300003000c0c3f330c1
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcf0f3c0cc0f333cf3fec3f83fec0fb3fd000803e03f8033
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 1124793267
noncomputable def c56tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c100070010304ccc0000c003030fcc
noncomputable def c56tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40fdc3f403d0f073c13f0703d
noncomputable def c56tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c56tll c56tlr
noncomputable def c56trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffb0fe0ffb03e000b00200f80fe
noncomputable def c56trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf0f3c0ccc3303cccf3
noncomputable def c56tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c56trl c56trr
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c56t⟩
theorem c56tll_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tll.values = true := by
  decide +kernel
theorem c56tlr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tlr.values = true := by
  decide +kernel
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c56tll c56tlr (by decide +kernel) c56tll_closed c56tlr_closed
theorem c56trl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56trl.values = true := by
  decide +kernel
theorem c56trr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56trr.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c56trl c56trr (by decide +kernel) c56trl_closed c56trr_closed
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 1127849367
noncomputable def c57t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cc002c00803e30040c1000000c00040cd
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c57t⟩
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  decide +kernel
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 1127849567
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xb00203370c133070cd3c07001300433c000003c00040c1
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33333cccc3300cf0330ccf03e0cfb0c2cc080c200fb33e
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 1127889207
noncomputable def c59tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300d330400d0304c013c070c100073003c00c0000030000c03001
noncomputable def c59tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccf3300cc33eccfb03300fb302c30b002c3340020c0b03e
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c59t⟩
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tl.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tr.values = true := by
  decide +kernel
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 1127905207
noncomputable def c60tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0020300800cd0333400020f00433010000000010c00400c1
noncomputable def c60tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c330cccc00330c0cc0c3333308003e00c08c302303080c3e
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52226) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c60t⟩
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tl.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tr.values = true := by
  decide +kernel
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 2) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52226) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 1127913207
noncomputable def c61tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xb00233040cdc334f010307001000000130070c1
noncomputable def c61tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccccf33c0ccc330ccc33eccf803ecc0b0c2c0f8033
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c61t⟩
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tl.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tr.values = true := by
  decide +kernel
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 1127969387
noncomputable def c62tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3000103330cc0f303c0cf030c000000c03300fc0
noncomputable def c62tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33dccf4cc13f04c3d3c040c13004301cc070c1
noncomputable def c62tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c62tll c62tlr
noncomputable def c62trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0b3c2cc080c2c308002c008cfd03f70fd3ff4302
noncomputable def c62trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccf03330cc333c3fb3fec0f833eccf8033
noncomputable def c62tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c62trl c62trr
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c62t⟩
theorem c62tll_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tll.values = true := by
  decide +kernel
theorem c62tlr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tlr.values = true := by
  decide +kernel
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c62tll c62tlr (by decide +kernel) c62tll_closed c62tlr_closed
theorem c62trl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62trl.values = true := by
  decide +kernel
theorem c62trr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62trr.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c62trl c62trr (by decide +kernel) c62trl_closed c62trr_closed
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 1127969587
noncomputable def c63tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc004c01cff30fc0ff00013f003c0cf030c000000c033000fc
noncomputable def c63tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fdccf4c3d0cf4f3dcf04cc10f040c1cc04f01c304fc1
noncomputable def c63tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c63tll c63tlr
noncomputable def c63trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f833ecf0b0c20f0803ecc0b0020c08ffd0ff73fd00080c2
noncomputable def c63trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f33fccf330ccf3330fcc033c0cc3fe03fb0fecff8c33
noncomputable def c63tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c63trl c63trr
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c63t⟩
theorem c63tll_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tll.values = true := by
  decide +kernel
theorem c63tlr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tlr.values = true := by
  decide +kernel
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c63tll c63tlr (by decide +kernel) c63tll_closed c63tlr_closed
theorem c63trl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63trl.values = true := by
  decide +kernel
theorem c63trr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63trr.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c63trl c63trr (by decide +kernel) c63trl_closed c63trr_closed
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 1127985207
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f433c1cc0f400c10000000010c0040cc1
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc00330c0cc0f3e3000803c2000f8c0fe
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 2) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 8807993207
noncomputable def c65tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c1cf070c13c040c13304001c00730000003003c00c01
noncomputable def c65tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xb0020ff73fd3ff40fdc3f4c3d00f703d3cf4cfd
noncomputable def c65tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c65tll c65tlr
noncomputable def c65trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff803303fb0fe0ffb03e0cfb3c2cc0b0c200fb33e
noncomputable def c65trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf3fcc0cfc33ccf30fcc0f330ccf33c3cf3f3
noncomputable def c65tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c65trl c65trr
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c65t⟩
theorem c65tll_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tll.values = true := by
  decide +kernel
theorem c65tlr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tlr.values = true := by
  decide +kernel
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c65tll c65tlr (by decide +kernel) c65tll_closed c65tlr_closed
theorem c65trl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65trl.values = true := by
  decide +kernel
theorem c65trr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65trr.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c65trl c65trr (by decide +kernel) c65trl_closed c65trr_closed
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 21607993207
noncomputable def c66tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33043c103073013c070c13004001c0073c000003c03f00301
noncomputable def c66tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0083023ff43fdcff4002c3f4f3d03f433d3f04c3dccf4cfd
noncomputable def c66tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c66tll c66tlr
noncomputable def c66trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0330ff80fec3fb3fe0cf803ec0f83c2030b0c2cf0b33e
noncomputable def c66trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffcfccff3c3ff0f333ccf330ccf33303cc3f3
noncomputable def c66tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c66trl c66trr
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c66t⟩
theorem c66tll_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tll.values = true := by
  decide +kernel
theorem c66tlr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tlr.values = true := by
  decide +kernel
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c66tll c66tlr (by decide +kernel) c66tll_closed c66tlr_closed
theorem c66trl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66trl.values = true := by
  decide +kernel
theorem c66trr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66trr.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c66trl c66trr (by decide +kernel) c66trl_closed c66trr_closed
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 15211169207
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d0008301030403d0300cc00000c003c00001
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0330ccc03f330803e0c08f02030833e
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 16491089207
noncomputable def c68tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc013c00001c00430000030003003300
noncomputable def c68tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80cdc33400d03070c1330700d
noncomputable def c68tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c68tll c68tlr
noncomputable def c68trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e330803ec0f8f023008302cc0b0c2
noncomputable def c68trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccff03f0cfcf3300cf03330cc03f
noncomputable def c68tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c68trl c68trr
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c68t⟩
theorem c68tll_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tll.values = true := by
  decide +kernel
theorem c68tlr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tlr.values = true := by
  decide +kernel
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c68tll c68tlr (by decide +kernel) c68tll_closed c68tlr_closed
theorem c68trl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68trl.values = true := by
  decide +kernel
theorem c68trr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68trr.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c68trl c68trr (by decide +kernel) c68trl_closed c68trr_closed
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 19051089207
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c08002300830203040cd000030000043cd
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccf33fcc03f00ccc333f0803e0cf8f33
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 19051169207
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c080c20008c020c080c103f400100003c00c043fd
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3ccccf33fcc03330cc03e0f08fc20cf8333
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 21611041207
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08002300830100000c000040c1
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc33300fc33e0308cc200f8033
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 24171041207
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0ccc03f0cf8cc200f80333c08c020c080c1000000100080c2
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 25451041207
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f83fe03f8c3ef0f8cfef00800230080c100000010f0403e
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30fc0f3fff80330fcfc3f
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 1134249527
noncomputable def c74tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3343cd0004301030433c03f03c000000c000f03fc
noncomputable def c74tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fccc330cccf3300f833e0c080c20f08033
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c74t⟩
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tl.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tr.values = true := by
  decide +kernel
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 1134249567
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x80c103343cd03f03fc000003c0cf0001
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3333ccccf30cf803303083c200f8c33
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 21614273207
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3083c20f340020c0830103043c000000c000040cd
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcff300fc33f0cccf330cf803330cccf3
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 1134289207
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33ccccf300cc03e0cf8c3300080cd0f3400100003000304302
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 1134297207
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc20f340020c080c100000010c040cd
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333ccc3300f833e00cc333
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 1134305207
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc33e00ccf330c083cd00080c10000001033403e
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 1134313207
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33ccccf330cc33e00cc3330c083cd00080c10000001033403e
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 1134329527
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3040fd3ff00010c040fc33f0c3c00003c03cf03fc
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff330cc3333ccc03e0cf80c200083020f08033
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 1134369207
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30203f43fd000830100003c000040c1
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30cccf3333cc0330f0803e0cf8c33
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 2414377207
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc0f03fb00200f803303f40c10f0400100030003004002
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 15214377207
noncomputable def c84t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3330fc0fe000803e00cc3c130f40010003c0003040fd
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c84t⟩
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  decide +kernel
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 1134385207
noncomputable def c85t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fccf3333ccc330cf80330ccc3c2000830203f400000040c10ff403e
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c85t⟩
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  decide +kernel
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part010

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part012
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part012

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part013
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part013

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part015
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part015

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part017
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part017

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part019
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part019

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part020
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part020

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part021
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part021

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part022
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part022

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part023
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part023

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part025
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part025

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part026
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part026

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part027
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part027

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part028
noncomputable def c0M : Machine 4 := unpackMachine4 766339227
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc03d000803e303000100030003000c01
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 766339287
noncomputable def c1tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3d300f400010c00730010c030f00c000003000cc003f00c
noncomputable def c1tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f3fc3cfc033003cc30f3f00f8003300008003e300f8c033
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c1t⟩
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tl.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tr.values = true := by
  decide +kernel
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 2) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 25025547247
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf300fc002300803300070010000c00303003d
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 708795227
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc03d000800e303000100030003000c01
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 711995227
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc03d000800e303000100030003000c01
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 715195227
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc03d000800e303000100030003000c01
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 718395227
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc03d000800e303000100030003000c01
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 724795227
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc03d000800e303000100030003000c01
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 727995227
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc03d000800e303000100030003000c01
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 731195227
noncomputable def c9t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc03d000800e303000100030003000c01
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c9t⟩
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  decide +kernel
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 734395227
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc03d000800e303000100030003000c01
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 740795227
noncomputable def c11t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc03d000803e303000100030003000c01
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c11t⟩
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  decide +kernel
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 743995227
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc03d000803e303000100030003000c01
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 756795227
noncomputable def c13tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c03030c0303330000030003000f00
noncomputable def c13tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03e00cc03d30043013c04002
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c13t⟩
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  decide +kernel
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 759995227
noncomputable def c14tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x1c300c0c3c3330000030003000f00
noncomputable def c14tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03e00cc0023c040c100f4302
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c14t⟩
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tl.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tr.values = true := by
  decide +kernel
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 763195227
noncomputable def c15tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x4cc03030f0ccc00f00000300030030c0
noncomputable def c15tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300f80330ccc0023c0403d0cf40c2
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c15t⟩
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tl.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tr.values = true := by
  decide +kernel
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 766395227
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc03d000803e303000100030003000c01
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 1985595247
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3003c002300803300070010000c00303003d
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 4545595247
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3003c002300803300070010000c00303003d
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 8385595247
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3003c002300803300070010000c00303003d
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 9665595247
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3003c002300803300070010000c00303003d
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 10945595247
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3003c002300803300070010000c00303003d
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 17345595247
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf300fc002300803300070010000c00303003d
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 21185595247
noncomputable def c23tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3013c30001c0040c00000c003c00c0c
noncomputable def c23tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03303ccc02c30403d0008f02
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c23t⟩
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tl.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tr.values = true := by
  decide +kernel
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 22465595247
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10007001cc04c0c0000c003c00f0c
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03303cc30200f40023008f02
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 23745595247
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304001c0073013300c0c0000c003c00f0c
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00cc33303ccf020cf400230080c2
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 8385595267
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x100f7cc03030f0c0c00f000000c00f003f00
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc333ccc0f3cc0b0c23cf4002c008033
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 9665595267
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30100f4c0c3c300013c03f000000c00f003cc0
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc333ccc0f3cc0b0c23cf4002c008033
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 10945595267
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d30f4c0c3c300013c03f000000c00f003cc0
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc333ccc0f3cc0b0c2000b0020c08033
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 12225595267
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3d3030f0c0007f003303c000000c003c03cc0
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3033cc330cccf33cc0b0c23cf4002c008033
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 21185595267
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x4301ff00c0c3c33f00f303c000000c003c003c0
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff00ccc333ccf302c30800230f4f3dc00b3c2
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 22465595267
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0403d3030f0c0007f00f303c000000c003c03fc0
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff00ccc333ccf302c30b0023cf40020c0b3c2
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 23745595267
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf4c3d3c33fc03030001f303f003303c000000c003c00fc0
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303fc33300ccc333ccf0c20f0b0023cf4002cc0b3c2
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 705595287
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03dfc0300001000f4300c000003000cc000f00c
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cc30f33c3cfc033000080033300cc00f3
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 2) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 2) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 2) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 8385595427
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f3f00f3003000000c00f000f00
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03303ccf3d000403d30f4002
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 9665595427
noncomputable def c35tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3cc030f0f000000c00f003f00
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03303ccf3d0c0403d30f4002
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c35t⟩
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 10945595427
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3cc030f0f000000c00f003f00
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03303cc00200f4c3d3cf4302
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 21185595427
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3003c0ff00f000000c00f003f00
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff000803303ccc3d000430100f4f3d
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 22465595427
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cf303fc030f0f000000c00f003f00
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0c0803303ccf3d0f0403d30f4002
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 23745595427
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c3cf3cc03f03fc03c03f000000c00f000cc0
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0330ccc0f33cf400200f4c3d0cf43c2
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 708795447
noncomputable def c40t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303cc00e00f400230380013004c00000300030f3c01
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c40t⟩
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  decide +kernel
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 718395447
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3d300f400013c007f0010c0f0f03c000003000cc003f03c
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f3fc3cfc033003cc30f3fc038003300008300e3c038c033
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 2) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 724795447
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303cc00e00f40023038001300403c0000c0030f3c01
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 727995447
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc00230380330007c010000c0030f003d
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 731195447
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc0020038c0e0007c010000c0030f003d
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 763195447
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f01f304f3c0007c013300fc00000c003c00c3c
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0fe00cc3330f08c3e00f433d0008f3e
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 8385595467
noncomputable def c46t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c033300bc0203cc00100f403c0000c0030f0002
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c46t⟩
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  decide +kernel
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 9665595467
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303fc0200cc0f3000403d0000c0030f0002
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 12225595467
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc0200cc0f3000403d0000c0030f0002
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 8385595487
noncomputable def c49tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x403d3cf3c3c0cf3f3cf300f00fc03c000000c000c00c3c
noncomputable def c49tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fcf303cccf3033c033f0cff3df0f4f3d000bf33
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c49t⟩
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tl.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tr.values = true := by
  decide +kernel
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 9665595487
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30100f7f3cf0f0f3c0007f00f303c000000c003c00c3c
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fcf3fccc0f3033c00200ccf3df0f433dfcf7c33
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 21185595487
noncomputable def c51tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3003c0ff00f000000c00f003f00
noncomputable def c51tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3013ff3ffc0007cfc3cf3f3c33f03fc
noncomputable def c51tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c51tll c51tlr
noncomputable def c51trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300cfc33fccff3d30f7c3d3cf4002
noncomputable def c51trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffc0ffffcfc3ffcfccff
noncomputable def c51tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c51trl c51trr
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c51t⟩
theorem c51tll_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tll.values = true := by
  decide +kernel
theorem c51tlr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tlr.values = true := by
  decide +kernel
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c51tll c51tlr (by decide +kernel) c51tll_closed c51tlr_closed
theorem c51trl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51trl.values = true := by
  decide +kernel
theorem c51trr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51trr.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c51trl c51trr (by decide +kernel) c51trl_closed c51trr_closed
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 22465595487
noncomputable def c52tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf3fc030f3c3c3c03f000000c00f003cc0
noncomputable def c52tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf4c3df0f4f3d00043c1f3f0ffcfff003d
noncomputable def c52tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c52tll c52tlr
noncomputable def c52trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc033f0cff33fff4002f3f43fd3ff4302
noncomputable def c52trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff0fcfff3f0fccff
noncomputable def c52tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c52trl c52trr
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c52t⟩
theorem c52tll_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tll.values = true := by
  decide +kernel
theorem c52tlr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tlr.values = true := by
  decide +kernel
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c52tll c52tlr (by decide +kernel) c52tll_closed c52tlr_closed
theorem c52trl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52trl.values = true := by
  decide +kernel
theorem c52trr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52trr.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c52trl c52trr (by decide +kernel) c52trl_closed c52trr_closed
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 25131051207
noncomputable def c53t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf300fcc0200f80333004c0d00030000004002
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 830251207
noncomputable def c54t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3000803e00ccc0100030000004c0d
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c54t⟩
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  decide +kernel
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 2110259207
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3003cc0200f80333004c0d0000001c004002
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 8510259207
noncomputable def c56t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3003cc0200f80333004c0d0000001c004002
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 14910259207
noncomputable def c57t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf300fc03e0008c0200ccc0100340010000c00c004c0d
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c57t⟩
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  decide +kernel
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 21310259207
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c10c073013c0700100000c00004c01
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03303ccf023c34002300803e
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 8510267207
noncomputable def c59tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d000bf01f304c0d3007c0100003000004f01
noncomputable def c59tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc333ccc0f330f8f3ecc0b0c200f8033
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c59t⟩
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tl.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tr.values = true := by
  decide +kernel
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 21310267207
noncomputable def c60tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3034f0dfc07cc1ff07c010c0400100003c03004f01
noncomputable def c60tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff00ccc333ccc03e30fb0c2c00b302cf08f3e
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c60t⟩
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tl.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tr.values = true := by
  decide +kernel
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 830275207
noncomputable def c61tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3e3c037f00d0000b30010000000010c004300d
noncomputable def c61tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cc30f33c3cfc033f00f80033300cc00f3
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c61t⟩
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tl.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tr.values = true := by
  decide +kernel
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 2) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 8510339207
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf304f01fc04c0100003000007c01
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03303ccc3e3cf400200f8f3e
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 21310339207
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc10c04f01fc04c0100003c00007c01
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cf803303cc03e30f4f3d0008c3e
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 2110347207
noncomputable def c64t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3303fc0200f80333004c3d00030000004002
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c64t⟩
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  decide +kernel
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 830371427
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303ccc3d000803e03f00010003c0030f0c01
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 14916795207
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf300fcc0e300800e00ccc0100f4c0000030000004002
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 14919995207
noncomputable def c67t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf300fcc023038033c00403d0000c000004002
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c67t⟩
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  decide +kernel
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 14926395207
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330020c03bc03d00008300200004003d000003000cc000c03d
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03ff00fcf0f3fc3cc003ff00cc00f3fc0380033300cc30f3
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 2) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 25156643207
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf300fc00e3038033300400200030000004c02
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 25159843207
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303803303cc0020000001c004c02
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 25188651207
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f00cc0f300f80023008c3e00340013004c000003000f000c0d
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 25188659207
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf300fcc0230f8033c004c0d0003c000004002
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 25188675207
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330020c0fbf00d00008300200004300d00000f000fc000f00d
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03ff00fcf0f3fc3cc003ff00cc00f3fc0f80033300cc30f3
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 2) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 25188699207
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf300fcc0230f80330034c0d0003c000004002
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 25188707207
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf300fcc3e300803e00cc00d3037c000000c000004002
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 25188715207
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3e00cc0f330340020003c000004c02
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 25188779207
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d00043c130f7cc00003c00fc03fc0
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cf803303ccf020008c020c08c3e
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part028

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part031
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part031

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part033
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part033

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part034
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part034

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part035
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part035

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part037
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part037

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part038
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part038

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part040
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part040

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part041
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part041

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part043
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part043

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part044
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part044

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part046
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part046

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part049
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part049

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part050
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part050

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part051
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part051

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part052
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part052

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part059
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part059

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part060
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part060

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part066
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part066

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part067
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part067

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part072
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part072

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part073
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part073

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part074
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part074

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part080
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part080

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part081
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part081

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part082
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part082

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part084
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part084

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part085
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part085

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part086
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part086

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part088
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part088

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part089
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part089

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part092
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part092

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part094
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part094

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part095
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part095

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part097
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part097

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part098
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part098

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part100
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part100

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part101
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part101

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part104
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part104

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part106
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part106

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part107
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part107

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part109
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part109

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part113
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part113

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part121
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part121

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part122
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part122

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part125
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part125

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part126
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part126

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part127
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part127

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part128
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part128

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part131
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part131

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part132
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part132

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part133
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part133

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part139
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part139

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part140
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part140

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part141
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part141

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part143
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part143

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part146
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part146

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part152
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part152

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part155
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part155

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part156
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part156

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part159
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part159

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part162
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part162

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part165
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part165

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part167
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part167

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part183
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part183

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part184
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part184

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part189
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part189

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part190
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part190

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part191
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part191

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part197
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part197

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part198
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part198

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part199
noncomputable def db : CertificateDB4 := .empty
end SchneewolfMath.BusyBeaver.BB4.Part199

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part000
noncomputable def p0 : PartialMachine 4 := unpackPartial4 7
theorem b0 : SubtreeBound4 7 1 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part000

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part001
noncomputable def p0 : PartialMachine 4 := unpackPartial4 890
theorem b0 : SubtreeBound4 6 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part001

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part002
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1331
theorem b0 : SubtreeBound4 6 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part002

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part003
noncomputable def p0 : PartialMachine 4 := unpackPartial4 390734
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part003

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part004
noncomputable def p0 : PartialMachine 4 := unpackPartial4 585215
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part004

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part005
noncomputable def p0 : PartialMachine 4 := unpackPartial4 779696
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part005

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part007
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1363139
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part007

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part008
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1557620
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part008

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part009
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1752101
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part009

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part010
noncomputable def db : CertificateDB4 := (.node 19103453657 c9 (.node 1607090885 c80 (.node 1598894900 c59 (.node 1594931234 c54 (.node 1112988857 c16 (.node 1031325359 c26 (.node 1031325317 c19 .empty .empty) .empty) (.node 1594921931 c53 (.node 1594903409 c52 .empty .empty) .empty)) (.node 1598848784 c57 (.node 1594931276 c56 (.node 1594931255 c55 .empty .empty) .empty) (.node 1598848994 c58 .empty .empty))) (.node 1607017154 c74 (.node 1598987720 c62 (.node 1598922683 c61 (.node 1598913422 c60 .empty .empty) .empty) (.node 1599006032 c64 (.node 1598987930 c63 .empty .empty) .empty)) (.node 1607072363 c78 (.node 1607063102 c77 (.node 1607017196 c75 .empty .empty) .empty) (.node 1607081624 c79 .empty .empty)))) (.node 14206635080 c65 (.node 6495833870 c4 (.node 1607174234 c85 (.node 1607155712 c82 (.node 1607109764 c81 .empty .empty) .empty) (.node 5209342055 c83 (.node 4694745329 c3 .empty .empty) .empty)) (.node 13638945125 c20 (.node 10098010952 c6 (.node 8296922411 c5 .empty .empty) .empty) (.node 13638945335 c32 .empty .empty))) (.node 17241122375 c27 (.node 15501276575 c7 (.node 15440033876 c33 (.node 15440033666 c21 .empty .empty) .empty) (.node 17241122207 c22 (.node 17241122165 c17 .empty .empty) .empty)) (.node 19042210937 c29 (.node 19042210748 c23 (.node 17302365116 c8 .empty .empty) .empty) (.node 19042210958 c34 .empty .empty))))) (.node 33671432663 c38 (.node 28108896362 c13 (.node 23220227465 c84 (.node 22836340493 c37 (.node 22828172291 c36 (.node 22705630739 c10 .empty .empty) .empty) (.node 23216134103 c67 (.node 22877162981 c35 .empty .empty) .empty)) (.node 26307807821 c12 (.node 25017130034 c68 (.node 24506719280 c11 .empty .empty) .empty) (.node 28104812261 c1 .empty .empty))) (.node 32217520490 c66 (.node 31649830535 c24 (.node 28619399726 c70 (.node 28619307116 c69 .empty .empty) .empty) (.node 32213380823 c50 (.node 31706989343 c2 .empty .empty) .empty)) (.node 33450919265 c30 (.node 32225549777 c76 (.node 32221419371 c71 .empty .empty) .empty) (.node 33512161985 c14 .empty .empty)))) (.node 37053096347 c31 (.node 35252007785 c28 (.node 33683592356 c41 (.node 33675424154 c40 (.node 33671451185 c39 .empty .empty) .empty) (.node 35252007617 c25 (.node 35252007575 c18 .empty .empty) .empty)) (.node 35823596453 c72 (.node 35815557905 c51 (.node 35313250526 c15 .empty .empty) .empty) (.node 37053040571 c0 .empty .empty))) (.node 37273498613 c46 (.node 37236695399 c44 (.node 37232611571 c43 (.node 37232611361 c42 .empty .empty) .empty) (.node 37273480091 c45 .empty .empty)) (.node 37273544918 c49 (.node 37273535657 c48 (.node 37273526396 c47 .empty .empty) .empty) (.node 37624684994 c73 .empty .empty))))))
end SchneewolfMath.BusyBeaver.BB4.Part010

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part012
noncomputable def p0 : PartialMachine 4 := unpackPartial4 2530025
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part012

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part013
noncomputable def p0 : PartialMachine 4 := unpackPartial4 2724506
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part013

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part015
noncomputable def p0 : PartialMachine 4 := unpackPartial4 3307949
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part015

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part017
noncomputable def p0 : PartialMachine 4 := unpackPartial4 3696911
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part017

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part019
noncomputable def p0 : PartialMachine 4 := unpackPartial4 3095
theorem b0 : SubtreeBound4 6 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part019

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part020
noncomputable def p0 : PartialMachine 4 := unpackPartial4 3536
theorem b0 : SubtreeBound4 6 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part020

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part021
noncomputable def p0 : PartialMachine 4 := unpackPartial4 392939
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part021

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part022
noncomputable def p0 : PartialMachine 4 := unpackPartial4 587420
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part022

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part023
noncomputable def p0 : PartialMachine 4 := unpackPartial4 781901
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part023

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part025
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1365344
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part025

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part026
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1559825
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part026

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part027
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1754306
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part027

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part028
noncomputable def db : CertificateDB4 := (.node 15440035871 c27 (.node 1108925651 c45 (.node 1064000309 c8 (.node 1047663905 c5 (.node 1039495934 c40 (.node 1039495703 c3 (.node 1031327564 c33 .empty .empty) .empty) (.node 1043579804 c4 .empty .empty)) (.node 1059916208 c7 (.node 1051748237 c41 (.node 1051748006 c6 .empty .empty) .empty) (.node 1059916439 c42 .empty .empty))) (.node 1080336713 c11 (.node 1068084641 c44 (.node 1068084410 c9 (.node 1064000540 c43 .empty .empty) .empty) (.node 1072168511 c10 .empty .empty)) (.node 1104841319 c14 (.node 1100757218 c13 (.node 1084420814 c12 .empty .empty) .empty) (.node 1108925420 c15 .empty .empty)))) (.node 8235681686 c18 (.node 1198636685 c61 (.node 1113009521 c16 (.node 1112944757 c1 (.node 1112944694 c0 .empty .empty) .empty) (.node 1198608902 c54 .empty .empty)) (.node 4800795245 c55 (.node 4633504604 c17 (.node 1198748069 c65 .empty .empty) .empty) (.node 4800897116 c64 .empty .empty))) (.node 13638947561 c49 (.node 13638947498 c34 (.node 13638947330 c26 (.node 13638947309 c19 .empty .empty) .empty) (.node 13638947540 c46 .empty .empty)) (.node 13806330560 c62 (.node 13806247211 c59 (.node 13806237950 c56 .empty .empty) .empty) (.node 15440035850 c20 .empty .empty))))) (.node 31817215970 c63 (.node 22824090395 c66 (.node 17241124412 c28 (.node 15440036102 c50 (.node 15440036081 c47 (.node 15440036039 c35 .empty .empty) .empty) (.node 17241124391 c21 .empty .empty)) (.node 19042213163 c48 (.node 19042212953 c29 (.node 17241124580 c36 .empty .empty) .empty) (.node 22811680655 c57 .empty .empty))) (.node 31649832740 c30 (.node 26246567096 c22 (.node 22836342698 c68 (.node 22828174496 c67 .empty .empty) .empty) (.node 31649832719 c23 .empty .empty)) (.node 31817123360 c58 (.node 31649832971 c51 (.node 31649832908 c37 .empty .empty) .empty) (.node 31817132621 c60 .empty .empty)))) (.node 37232613503 c69 (.node 35252009801 c25 (.node 33450921449 c38 (.node 33450921281 c31 (.node 33450921260 c24 .empty .empty) .empty) (.node 33450921512 c52 .empty .empty)) (.node 37053042776 c2 (.node 35252009990 c39 (.node 35252009822 c32 .empty .empty) .empty) (.node 37195875116 c53 .empty .empty))) (.node 37273528601 c74 (.node 37273482296 c72 (.node 37273473035 c71 (.node 37236697604 c70 .empty .empty) .empty) (.node 37273500818 c73 .empty .empty)) (.node 37273547123 c76 (.node 37273537862 c75 .empty .empty) (.node 37273621211 c77 .empty .empty))))))
end SchneewolfMath.BusyBeaver.BB4.Part028

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part031
noncomputable def p0 : PartialMachine 4 := unpackPartial4 2726711
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part031

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part033
noncomputable def p0 : PartialMachine 4 := unpackPartial4 3310154
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part033

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part034
noncomputable def p0 : PartialMachine 4 := unpackPartial4 3504635
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part034

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part035
noncomputable def p0 : PartialMachine 4 := unpackPartial4 3699116
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part035

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part037
noncomputable def p0 : PartialMachine 4 := unpackPartial4 23822
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part037

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part038
noncomputable def p0 : PartialMachine 4 := unpackPartial4 33083
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part038

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part040
noncomputable def p0 : PartialMachine 4 := unpackPartial4 70127
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part040

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part041
noncomputable def p0 : PartialMachine 4 := unpackPartial4 79388
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part041

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part043
noncomputable def p0 : PartialMachine 4 := unpackPartial4 116432
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part043

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part044
noncomputable def p0 : PartialMachine 4 := unpackPartial4 125693
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part044

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part046
noncomputable def p0 : PartialMachine 4 := unpackPartial4 162737
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part046

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part049
noncomputable def p0 : PartialMachine 4 := unpackPartial4 5741
theorem b0 : SubtreeBound4 6 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part049

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part050
noncomputable def p0 : PartialMachine 4 := unpackPartial4 395144
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part050

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part051
noncomputable def p0 : PartialMachine 4 := unpackPartial4 589625
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part051

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part052
noncomputable def p0 : PartialMachine 4 := unpackPartial4 784106
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part052

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part059
noncomputable def p0 : PartialMachine 4 := unpackPartial4 2534435
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part059

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part060
noncomputable def p0 : PartialMachine 4 := unpackPartial4 2728916
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part060

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part066
noncomputable def p0 : PartialMachine 4 := unpackPartial4 7505
theorem b0 : SubtreeBound4 6 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part066

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part067
noncomputable def p0 : PartialMachine 4 := unpackPartial4 7946
theorem b0 : SubtreeBound4 6 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part067

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part072
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1369754
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part072

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part073
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1564235
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part073

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part074
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1758716
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part074

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part080
noncomputable def p0 : PartialMachine 4 := unpackPartial4 3314564
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part080

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part081
noncomputable def p0 : PartialMachine 4 := unpackPartial4 3509045
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part081

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part082
noncomputable def p0 : PartialMachine 4 := unpackPartial4 3703526
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part082

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part084
noncomputable def p0 : PartialMachine 4 := unpackPartial4 17
theorem b0 : SubtreeBound4 7 1 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part084

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part085
noncomputable def p0 : PartialMachine 4 := unpackPartial4 942
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part085

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part086
noncomputable def p0 : PartialMachine 4 := unpackPartial4 963
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part086

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part088
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1047
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part088

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part089
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1068
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part089

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part092
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1173
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part092

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part094
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1257
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part094

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part095
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1278
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part095

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part097
noncomputable def p0 : PartialMachine 4 := unpackPartial4 19863
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part097

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part098
noncomputable def p0 : PartialMachine 4 := unpackPartial4 29124
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part098

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part100
noncomputable def p0 : PartialMachine 4 := unpackPartial4 66168
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part100

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part101
noncomputable def p0 : PartialMachine 4 := unpackPartial4 75429
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part101

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part104
noncomputable def p0 : PartialMachine 4 := unpackPartial4 121734
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part104

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part106
noncomputable def p0 : PartialMachine 4 := unpackPartial4 158778
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part106

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part107
noncomputable def p0 : PartialMachine 4 := unpackPartial4 168039
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part107

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part109
noncomputable def p0 : PartialMachine 4 := unpackPartial4 8169984
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part109

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part113
noncomputable def p0 : PartialMachine 4 := unpackPartial4 28590489
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part113

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part121
noncomputable def p0 : PartialMachine 4 := unpackPartial4 69431499
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part121

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part122
noncomputable def p0 : PartialMachine 4 := unpackPartial4 73515600
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part122

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part125
noncomputable def p0 : PartialMachine 4 := unpackPartial4 3105
theorem b0 : SubtreeBound4 6 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part125

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part126
noncomputable def p0 : PartialMachine 4 := unpackPartial4 3546
theorem b0 : SubtreeBound4 6 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part126

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part127
noncomputable def p0 : PartialMachine 4 := unpackPartial4 392949
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part127

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part128
noncomputable def p0 : PartialMachine 4 := unpackPartial4 587430
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part128

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part131
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1365354
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part131

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part132
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1559835
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part132

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part133
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1754316
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part133

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part139
noncomputable def p0 : PartialMachine 4 := unpackPartial4 3310164
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part139

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part140
noncomputable def p0 : PartialMachine 4 := unpackPartial4 3504645
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part140

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part141
noncomputable def p0 : PartialMachine 4 := unpackPartial4 3699126
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part141

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part143
noncomputable def p0 : PartialMachine 4 := unpackPartial4 5352
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part143

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part146
noncomputable def p0 : PartialMachine 4 := unpackPartial4 5457
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part146

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part152
noncomputable def p0 : PartialMachine 4 := unpackPartial4 5667
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part152

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part155
noncomputable def p0 : PartialMachine 4 := unpackPartial4 24273
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part155

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part156
noncomputable def p0 : PartialMachine 4 := unpackPartial4 33534
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part156

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part159
noncomputable def p0 : PartialMachine 4 := unpackPartial4 79839
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part159

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part162
noncomputable def p0 : PartialMachine 4 := unpackPartial4 126144
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part162

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part165
noncomputable def p0 : PartialMachine 4 := unpackPartial4 172449
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part165

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part167
noncomputable def p0 : PartialMachine 4 := unpackPartial4 8174394
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part167

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part183
noncomputable def p0 : PartialMachine 4 := unpackPartial4 7515
theorem b0 : SubtreeBound4 6 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part183

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part184
noncomputable def p0 : PartialMachine 4 := unpackPartial4 7956
theorem b0 : SubtreeBound4 6 2 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part184

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part189
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1369764
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part189

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part190
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1564245
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part190

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part191
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1758726
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part191

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part197
noncomputable def p0 : PartialMachine 4 := unpackPartial4 3314574
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part197

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part198
noncomputable def p0 : PartialMachine 4 := unpackPartial4 3509055
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part198

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part199
noncomputable def p0 : PartialMachine 4 := unpackPartial4 3703536
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part199

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part000
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 7 1 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part000

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part001
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 6 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part001

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part002
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 6 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part002

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part003
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part003

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part004
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part004

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part005
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part005

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part007
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part007

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part008
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part008

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part009
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part009

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part010
noncomputable def p1 : PartialMachine 4 := unpackPartial4 173478824
theorem b1 : SubtreeBound4 4 4 false p1 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2 : PartialMachine 4 := unpackPartial4 259244945
theorem b2 : SubtreeBound4 4 4 false p2 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p3 : PartialMachine 4 := unpackPartial4 345011066
theorem b3 : SubtreeBound4 4 4 false p3 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p4 : PartialMachine 4 := unpackPartial4 430777187
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p5 : PartialMachine 4 := unpackPartial4 602309429
theorem b5 : SubtreeBound4 4 4 false p5 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p6 : PartialMachine 4 := unpackPartial4 688075550
theorem b6 : SubtreeBound4 4 4 false p6 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p7 : PartialMachine 4 := unpackPartial4 773841671
theorem b7 : SubtreeBound4 4 4 false p7 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p8 : PartialMachine 4 := unpackPartial4 859607792
theorem b8 : SubtreeBound4 4 4 false p8 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p10 : PartialMachine 4 := unpackPartial4 1031158556
theorem b10 : SubtreeBound4 3 4 false p10 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p11 : PartialMachine 4 := unpackPartial4 1031167817
theorem b11 : SubtreeBound4 3 4 false p11 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p12 : PartialMachine 4 := unpackPartial4 1031177078
theorem b12 : SubtreeBound4 3 4 false p12 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p13 : PartialMachine 4 := unpackPartial4 1031186339
theorem b13 : SubtreeBound4 3 4 false p13 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p14 : PartialMachine 4 := unpackPartial4 1031204861
theorem b14 : SubtreeBound4 3 4 false p14 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p15 : PartialMachine 4 := unpackPartial4 1031214122
theorem b15 : SubtreeBound4 3 4 false p15 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p16 : PartialMachine 4 := unpackPartial4 1031223383
theorem b16 : SubtreeBound4 3 4 false p16 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p17 : PartialMachine 4 := unpackPartial4 1031232644
theorem b17 : SubtreeBound4 3 4 false p17 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p18 : PartialMachine 4 := unpackPartial4 1031251166
theorem b18 : SubtreeBound4 3 4 false p18 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p19 : PartialMachine 4 := unpackPartial4 1031260427
theorem b19 : SubtreeBound4 3 4 false p19 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p21 : PartialMachine 4 := unpackPartial4 4633446770
theorem b21 : SubtreeBound4 2 4 false p21 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p22 : PartialMachine 4 := unpackPartial4 6434535311
theorem b22 : SubtreeBound4 2 4 false p22 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p23 : PartialMachine 4 := unpackPartial4 8235623852
theorem b23 : SubtreeBound4 2 4 false p23 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p24 : PartialMachine 4 := unpackPartial4 10036712393
theorem b24 : SubtreeBound4 2 4 false p24 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p25 : PartialMachine 4 := unpackPartial4 13638889475
theorem b25 : SubtreeBound4 2 4 false p25 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p26 : PartialMachine 4 := unpackPartial4 15439978016
theorem b26 : SubtreeBound4 2 4 false p26 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p27 : PartialMachine 4 := unpackPartial4 17241066557
theorem b27 : SubtreeBound4 2 4 false p27 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p28 : PartialMachine 4 := unpackPartial4 19042155098
theorem b28 : SubtreeBound4 2 4 false p28 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p29 : PartialMachine 4 := unpackPartial4 22644332180
theorem b29 : SubtreeBound4 2 4 false p29 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p30 : PartialMachine 4 := unpackPartial4 24445420721
theorem b30 : SubtreeBound4 2 4 false p30 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p31 : PartialMachine 4 := unpackPartial4 26246509262
theorem b31 : SubtreeBound4 2 4 false p31 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p32 : PartialMachine 4 := unpackPartial4 28047597803
theorem b32 : SubtreeBound4 2 4 false p32 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p33 : PartialMachine 4 := unpackPartial4 31649774885
theorem b33 : SubtreeBound4 2 4 false p33 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p34 : PartialMachine 4 := unpackPartial4 33450863426
theorem b34 : SubtreeBound4 2 4 false p34 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p51 : PartialMachine 4 := unpackPartial4 35251951967
theorem b51 : SubtreeBound4 2 4 false p51 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p52 : PartialMachine 4 := unpackPartial4 37053040508
theorem b52 : SubtreeBound4 2 4 false p52 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p69 : PartialMachine 4 := unpackPartial4 1031278949
theorem b69 : SubtreeBound4 3 4 false p69 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p70 : PartialMachine 4 := unpackPartial4 1031297471
theorem b70 : SubtreeBound4 3 4 false p70 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p72 : PartialMachine 4 := unpackPartial4 1039474934
theorem b72 : SubtreeBound4 2 4 false p72 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p73 : PartialMachine 4 := unpackPartial4 1043559035
theorem b73 : SubtreeBound4 2 4 false p73 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p74 : PartialMachine 4 := unpackPartial4 1047643136
theorem b74 : SubtreeBound4 2 4 false p74 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p75 : PartialMachine 4 := unpackPartial4 1051727237
theorem b75 : SubtreeBound4 2 4 false p75 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p76 : PartialMachine 4 := unpackPartial4 1059895439
theorem b76 : SubtreeBound4 2 4 false p76 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p77 : PartialMachine 4 := unpackPartial4 1063979540
theorem b77 : SubtreeBound4 2 4 false p77 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p78 : PartialMachine 4 := unpackPartial4 1068063641
theorem b78 : SubtreeBound4 2 4 false p78 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p79 : PartialMachine 4 := unpackPartial4 1072147742
theorem b79 : SubtreeBound4 2 4 false p79 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p80 : PartialMachine 4 := unpackPartial4 1080315944
theorem b80 : SubtreeBound4 2 4 false p80 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p81 : PartialMachine 4 := unpackPartial4 1084400045
theorem b81 : SubtreeBound4 2 4 false p81 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p82 : PartialMachine 4 := unpackPartial4 1088484146
theorem b82 : SubtreeBound4 2 4 false p82 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p99 : PartialMachine 4 := unpackPartial4 1092568247
theorem b99 : SubtreeBound4 2 4 false p99 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p116 : PartialMachine 4 := unpackPartial4 1100736449
theorem b116 : SubtreeBound4 2 4 false p116 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p117 : PartialMachine 4 := unpackPartial4 1104820550
theorem b117 : SubtreeBound4 2 4 false p117 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p118 : PartialMachine 4 := unpackPartial4 1108904651
theorem b118 : SubtreeBound4 2 4 false p118 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p119 : PartialMachine 4 := unpackPartial4 1112988752
theorem b119 : SubtreeBound4 2 4 false p119 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p136 : PartialMachine 4 := unpackPartial4 1031315993
theorem b136 : SubtreeBound4 3 4 false p136 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p138 : PartialMachine 4 := unpackPartial4 1031325296
theorem b138 : SubtreeBound4 2 4 false p138 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p155 : PartialMachine 4 := unpackPartial4 1031325317
theorem b155 : SubtreeBound4 2 4 false p155 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p156 : PartialMachine 4 := unpackPartial4 1031325338
theorem b156 : SubtreeBound4 2 4 false p156 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p173 : PartialMachine 4 := unpackPartial4 1031325359
theorem b173 : SubtreeBound4 2 4 false p173 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p174 : PartialMachine 4 := unpackPartial4 1031325401
theorem b174 : SubtreeBound4 2 4 false p174 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p175 : PartialMachine 4 := unpackPartial4 1031325422
theorem b175 : SubtreeBound4 2 4 false p175 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p176 : PartialMachine 4 := unpackPartial4 1031325443
theorem b176 : SubtreeBound4 2 4 false p176 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p193 : PartialMachine 4 := unpackPartial4 1031325464
theorem b193 : SubtreeBound4 2 4 false p193 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p210 : PartialMachine 4 := unpackPartial4 1031325506
theorem b210 : SubtreeBound4 2 4 false p210 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p227 : PartialMachine 4 := unpackPartial4 1031325527
theorem b227 : SubtreeBound4 2 4 false p227 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p244 : PartialMachine 4 := unpackPartial4 1031325548
theorem b244 : SubtreeBound4 2 4 false p244 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part010

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part010
noncomputable def p261 : PartialMachine 4 := unpackPartial4 1031325569
theorem b261 : SubtreeBound4 2 4 false p261 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p278 : PartialMachine 4 := unpackPartial4 1031325611
theorem b278 : SubtreeBound4 2 4 false p278 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p279 : PartialMachine 4 := unpackPartial4 1031325632
theorem b279 : SubtreeBound4 2 4 false p279 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p280 : PartialMachine 4 := unpackPartial4 1031325653
theorem b280 : SubtreeBound4 2 4 false p280 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p297 : PartialMachine 4 := unpackPartial4 1031325674
theorem b297 : SubtreeBound4 2 4 false p297 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p314 : PartialMachine 4 := unpackPartial4 1116906155
theorem b314 : SubtreeBound4 4 4 false p314 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p316 : PartialMachine 4 := unpackPartial4 4804849358
theorem b316 : SubtreeBound4 3 4 false p316 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p317 : PartialMachine 4 := unpackPartial4 6605937899
theorem b317 : SubtreeBound4 3 4 false p317 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p318 : PartialMachine 4 := unpackPartial4 8407026440
theorem b318 : SubtreeBound4 3 4 false p318 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p319 : PartialMachine 4 := unpackPartial4 10208114981
theorem b319 : SubtreeBound4 3 4 false p319 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p320 : PartialMachine 4 := unpackPartial4 13810292063
theorem b320 : SubtreeBound4 3 4 false p320 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p321 : PartialMachine 4 := unpackPartial4 15611380604
theorem b321 : SubtreeBound4 3 4 false p321 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p322 : PartialMachine 4 := unpackPartial4 17412469145
theorem b322 : SubtreeBound4 3 4 false p322 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p323 : PartialMachine 4 := unpackPartial4 19213557686
theorem b323 : SubtreeBound4 3 4 false p323 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p325 : PartialMachine 4 := unpackPartial4 22815753290
theorem b325 : SubtreeBound4 2 4 false p325 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p326 : PartialMachine 4 := unpackPartial4 22815762551
theorem b326 : SubtreeBound4 2 4 false p326 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p327 : PartialMachine 4 := unpackPartial4 22815771812
theorem b327 : SubtreeBound4 2 4 false p327 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p328 : PartialMachine 4 := unpackPartial4 22815781073
theorem b328 : SubtreeBound4 2 4 false p328 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p329 : PartialMachine 4 := unpackPartial4 22815799595
theorem b329 : SubtreeBound4 2 4 false p329 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p330 : PartialMachine 4 := unpackPartial4 22815808856
theorem b330 : SubtreeBound4 2 4 false p330 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p331 : PartialMachine 4 := unpackPartial4 22815818117
theorem b331 : SubtreeBound4 2 4 false p331 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p332 : PartialMachine 4 := unpackPartial4 22815827378
theorem b332 : SubtreeBound4 2 4 false p332 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p333 : PartialMachine 4 := unpackPartial4 22815845900
theorem b333 : SubtreeBound4 2 4 false p333 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p334 : PartialMachine 4 := unpackPartial4 22815855161
theorem b334 : SubtreeBound4 2 4 false p334 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p335 : PartialMachine 4 := unpackPartial4 22815864422
theorem b335 : SubtreeBound4 2 4 false p335 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p336 : PartialMachine 4 := unpackPartial4 22815873683
theorem b336 : SubtreeBound4 2 4 false p336 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p337 : PartialMachine 4 := unpackPartial4 22815892205
theorem b337 : SubtreeBound4 2 4 false p337 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p338 : PartialMachine 4 := unpackPartial4 22815901466
theorem b338 : SubtreeBound4 2 4 false p338 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p355 : PartialMachine 4 := unpackPartial4 22815910727
theorem b355 : SubtreeBound4 2 4 false p355 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p356 : PartialMachine 4 := unpackPartial4 22815919988
theorem b356 : SubtreeBound4 2 4 false p356 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p373 : PartialMachine 4 := unpackPartial4 24616823309
theorem b373 : SubtreeBound4 3 4 false p373 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p374 : PartialMachine 4 := unpackPartial4 26417911850
theorem b374 : SubtreeBound4 3 4 false p374 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p375 : PartialMachine 4 := unpackPartial4 28219000391
theorem b375 : SubtreeBound4 3 4 false p375 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p376 : PartialMachine 4 := unpackPartial4 31821177473
theorem b376 : SubtreeBound4 3 4 false p376 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p378 : PartialMachine 4 := unpackPartial4 33630434216
theorem b378 : SubtreeBound4 2 4 false p378 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p379 : PartialMachine 4 := unpackPartial4 33634518317
theorem b379 : SubtreeBound4 2 4 false p379 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p380 : PartialMachine 4 := unpackPartial4 33638602418
theorem b380 : SubtreeBound4 2 4 false p380 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p381 : PartialMachine 4 := unpackPartial4 33642686519
theorem b381 : SubtreeBound4 2 4 false p381 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p382 : PartialMachine 4 := unpackPartial4 33650854721
theorem b382 : SubtreeBound4 2 4 false p382 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p383 : PartialMachine 4 := unpackPartial4 33654938822
theorem b383 : SubtreeBound4 2 4 false p383 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p384 : PartialMachine 4 := unpackPartial4 33659022923
theorem b384 : SubtreeBound4 2 4 false p384 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p385 : PartialMachine 4 := unpackPartial4 33663107024
theorem b385 : SubtreeBound4 2 4 false p385 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p386 : PartialMachine 4 := unpackPartial4 33671275226
theorem b386 : SubtreeBound4 2 4 false p386 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p403 : PartialMachine 4 := unpackPartial4 33675359327
theorem b403 : SubtreeBound4 2 4 false p403 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p420 : PartialMachine 4 := unpackPartial4 33679443428
theorem b420 : SubtreeBound4 2 4 false p420 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p421 : PartialMachine 4 := unpackPartial4 33683527529
theorem b421 : SubtreeBound4 2 4 false p421 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p438 : PartialMachine 4 := unpackPartial4 33691695731
theorem b438 : SubtreeBound4 2 4 false p438 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p439 : PartialMachine 4 := unpackPartial4 33695779832
theorem b439 : SubtreeBound4 2 4 false p439 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p440 : PartialMachine 4 := unpackPartial4 33699863933
theorem b440 : SubtreeBound4 2 4 false p440 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p441 : PartialMachine 4 := unpackPartial4 33703948034
theorem b441 : SubtreeBound4 2 4 false p441 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p442 : PartialMachine 4 := unpackPartial4 35423354555
theorem b442 : SubtreeBound4 3 4 false p442 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p444 : PartialMachine 4 := unpackPartial4 37232611298
theorem b444 : SubtreeBound4 2 4 false p444 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p461 : PartialMachine 4 := unpackPartial4 37236695399
theorem b461 : SubtreeBound4 2 4 false p461 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p462 : PartialMachine 4 := unpackPartial4 37240779500
theorem b462 : SubtreeBound4 2 4 false p462 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p463 : PartialMachine 4 := unpackPartial4 37244863601
theorem b463 : SubtreeBound4 2 4 false p463 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p464 : PartialMachine 4 := unpackPartial4 37253031803
theorem b464 : SubtreeBound4 2 4 false p464 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p481 : PartialMachine 4 := unpackPartial4 37257115904
theorem b481 : SubtreeBound4 2 4 false p481 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p498 : PartialMachine 4 := unpackPartial4 37261200005
theorem b498 : SubtreeBound4 2 4 false p498 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p499 : PartialMachine 4 := unpackPartial4 37265284106
theorem b499 : SubtreeBound4 2 4 false p499 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p500 : PartialMachine 4 := unpackPartial4 37273452308
theorem b500 : SubtreeBound4 2 4 false p500 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part010

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part010
noncomputable def p517 : PartialMachine 4 := unpackPartial4 37277536409
theorem b517 : SubtreeBound4 2 4 false p517 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p534 : PartialMachine 4 := unpackPartial4 37281620510
theorem b534 : SubtreeBound4 2 4 false p534 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p535 : PartialMachine 4 := unpackPartial4 37285704611
theorem b535 : SubtreeBound4 2 4 false p535 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p536 : PartialMachine 4 := unpackPartial4 37293872813
theorem b536 : SubtreeBound4 2 4 false p536 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p553 : PartialMachine 4 := unpackPartial4 37297956914
theorem b553 : SubtreeBound4 2 4 false p553 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p570 : PartialMachine 4 := unpackPartial4 37302041015
theorem b570 : SubtreeBound4 2 4 false p570 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p571 : PartialMachine 4 := unpackPartial4 37306125116
theorem b571 : SubtreeBound4 2 4 false p571 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p572 : PartialMachine 4 := unpackPartial4 1288438397
theorem b572 : SubtreeBound4 4 4 false p572 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p573 : PartialMachine 4 := unpackPartial4 1459970639
theorem b573 : SubtreeBound4 4 4 false p573 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p575 : PartialMachine 4 := unpackPartial4 1553904962
theorem b575 : SubtreeBound4 3 4 false p575 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p576 : PartialMachine 4 := unpackPartial4 1557989063
theorem b576 : SubtreeBound4 3 4 false p576 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p577 : PartialMachine 4 := unpackPartial4 1562073164
theorem b577 : SubtreeBound4 3 4 false p577 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p578 : PartialMachine 4 := unpackPartial4 1566157265
theorem b578 : SubtreeBound4 3 4 false p578 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p579 : PartialMachine 4 := unpackPartial4 1574325467
theorem b579 : SubtreeBound4 3 4 false p579 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p580 : PartialMachine 4 := unpackPartial4 1578409568
theorem b580 : SubtreeBound4 3 4 false p580 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p581 : PartialMachine 4 := unpackPartial4 1582493669
theorem b581 : SubtreeBound4 3 4 false p581 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p582 : PartialMachine 4 := unpackPartial4 1586577770
theorem b582 : SubtreeBound4 3 4 false p582 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p584 : PartialMachine 4 := unpackPartial4 1594764494
theorem b584 : SubtreeBound4 2 4 false p584 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p585 : PartialMachine 4 := unpackPartial4 1594773755
theorem b585 : SubtreeBound4 2 4 false p585 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p586 : PartialMachine 4 := unpackPartial4 1594783016
theorem b586 : SubtreeBound4 2 4 false p586 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p587 : PartialMachine 4 := unpackPartial4 1594792277
theorem b587 : SubtreeBound4 2 4 false p587 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p588 : PartialMachine 4 := unpackPartial4 1594810799
theorem b588 : SubtreeBound4 2 4 false p588 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p589 : PartialMachine 4 := unpackPartial4 1594820060
theorem b589 : SubtreeBound4 2 4 false p589 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p590 : PartialMachine 4 := unpackPartial4 1594829321
theorem b590 : SubtreeBound4 2 4 false p590 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p591 : PartialMachine 4 := unpackPartial4 1594838582
theorem b591 : SubtreeBound4 2 4 false p591 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p592 : PartialMachine 4 := unpackPartial4 1594857104
theorem b592 : SubtreeBound4 2 4 false p592 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p593 : PartialMachine 4 := unpackPartial4 1594866365
theorem b593 : SubtreeBound4 2 4 false p593 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p594 : PartialMachine 4 := unpackPartial4 1594875626
theorem b594 : SubtreeBound4 2 4 false p594 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p611 : PartialMachine 4 := unpackPartial4 1594884887
theorem b611 : SubtreeBound4 2 4 false p611 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p628 : PartialMachine 4 := unpackPartial4 1594903409
theorem b628 : SubtreeBound4 2 4 false p628 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p629 : PartialMachine 4 := unpackPartial4 1594912670
theorem b629 : SubtreeBound4 2 4 false p629 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p630 : PartialMachine 4 := unpackPartial4 1594921931
theorem b630 : SubtreeBound4 2 4 false p630 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p631 : PartialMachine 4 := unpackPartial4 1594931192
theorem b631 : SubtreeBound4 2 4 false p631 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p649 : PartialMachine 4 := unpackPartial4 1598848595
theorem b649 : SubtreeBound4 2 4 false p649 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p666 : PartialMachine 4 := unpackPartial4 1598857856
theorem b666 : SubtreeBound4 2 4 false p666 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p667 : PartialMachine 4 := unpackPartial4 1598867117
theorem b667 : SubtreeBound4 2 4 false p667 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p668 : PartialMachine 4 := unpackPartial4 1598876378
theorem b668 : SubtreeBound4 2 4 false p668 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p685 : PartialMachine 4 := unpackPartial4 1598894900
theorem b685 : SubtreeBound4 2 4 false p685 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p686 : PartialMachine 4 := unpackPartial4 1598904161
theorem b686 : SubtreeBound4 2 4 false p686 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p687 : PartialMachine 4 := unpackPartial4 1598913422
theorem b687 : SubtreeBound4 2 4 false p687 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p688 : PartialMachine 4 := unpackPartial4 1598922683
theorem b688 : SubtreeBound4 2 4 false p688 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p689 : PartialMachine 4 := unpackPartial4 1598941205
theorem b689 : SubtreeBound4 2 4 false p689 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p706 : PartialMachine 4 := unpackPartial4 1598950466
theorem b706 : SubtreeBound4 2 4 false p706 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p707 : PartialMachine 4 := unpackPartial4 1598959727
theorem b707 : SubtreeBound4 2 4 false p707 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p708 : PartialMachine 4 := unpackPartial4 1598968988
theorem b708 : SubtreeBound4 2 4 false p708 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p725 : PartialMachine 4 := unpackPartial4 1598987510
theorem b725 : SubtreeBound4 2 4 false p725 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p742 : PartialMachine 4 := unpackPartial4 1598996771
theorem b742 : SubtreeBound4 2 4 false p742 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p743 : PartialMachine 4 := unpackPartial4 1599006032
theorem b743 : SubtreeBound4 2 4 false p743 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p744 : PartialMachine 4 := unpackPartial4 1599015293
theorem b744 : SubtreeBound4 2 4 false p744 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p762 : PartialMachine 4 := unpackPartial4 5205091256
theorem b762 : SubtreeBound4 2 4 false p762 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p763 : PartialMachine 4 := unpackPartial4 7006179797
theorem b763 : SubtreeBound4 2 4 false p763 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p764 : PartialMachine 4 := unpackPartial4 8807268338
theorem b764 : SubtreeBound4 2 4 false p764 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p765 : PartialMachine 4 := unpackPartial4 10608356879
theorem b765 : SubtreeBound4 2 4 false p765 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p766 : PartialMachine 4 := unpackPartial4 14210533961
theorem b766 : SubtreeBound4 2 4 false p766 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p767 : PartialMachine 4 := unpackPartial4 16011622502
theorem b767 : SubtreeBound4 2 4 false p767 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p768 : PartialMachine 4 := unpackPartial4 17812711043
theorem b768 : SubtreeBound4 2 4 false p768 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p769 : PartialMachine 4 := unpackPartial4 19613799584
theorem b769 : SubtreeBound4 2 4 false p769 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part010

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part010
noncomputable def p770 : PartialMachine 4 := unpackPartial4 23215976666
theorem b770 : SubtreeBound4 2 4 false p770 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p787 : PartialMachine 4 := unpackPartial4 25017065207
theorem b787 : SubtreeBound4 2 4 false p787 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p804 : PartialMachine 4 := unpackPartial4 26818153748
theorem b804 : SubtreeBound4 2 4 false p804 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p805 : PartialMachine 4 := unpackPartial4 28619242289
theorem b805 : SubtreeBound4 2 4 false p805 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p822 : PartialMachine 4 := unpackPartial4 32221419371
theorem b822 : SubtreeBound4 2 4 false p822 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p823 : PartialMachine 4 := unpackPartial4 34022507912
theorem b823 : SubtreeBound4 2 4 false p823 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p824 : PartialMachine 4 := unpackPartial4 35823596453
theorem b824 : SubtreeBound4 2 4 false p824 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p825 : PartialMachine 4 := unpackPartial4 37624684994
theorem b825 : SubtreeBound4 2 4 false p825 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p827 : PartialMachine 4 := unpackPartial4 1607016797
theorem b827 : SubtreeBound4 2 4 false p827 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p844 : PartialMachine 4 := unpackPartial4 1607026058
theorem b844 : SubtreeBound4 2 4 false p844 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p845 : PartialMachine 4 := unpackPartial4 1607035319
theorem b845 : SubtreeBound4 2 4 false p845 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p846 : PartialMachine 4 := unpackPartial4 1607044580
theorem b846 : SubtreeBound4 2 4 false p846 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p863 : PartialMachine 4 := unpackPartial4 1607063102
theorem b863 : SubtreeBound4 2 4 false p863 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p864 : PartialMachine 4 := unpackPartial4 1607072363
theorem b864 : SubtreeBound4 2 4 false p864 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p865 : PartialMachine 4 := unpackPartial4 1607081624
theorem b865 : SubtreeBound4 2 4 false p865 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p866 : PartialMachine 4 := unpackPartial4 1607090885
theorem b866 : SubtreeBound4 2 4 false p866 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p867 : PartialMachine 4 := unpackPartial4 1607109407
theorem b867 : SubtreeBound4 2 4 false p867 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p884 : PartialMachine 4 := unpackPartial4 1607118668
theorem b884 : SubtreeBound4 2 4 false p884 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p885 : PartialMachine 4 := unpackPartial4 1607127929
theorem b885 : SubtreeBound4 2 4 false p885 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p886 : PartialMachine 4 := unpackPartial4 1607137190
theorem b886 : SubtreeBound4 2 4 false p886 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p903 : PartialMachine 4 := unpackPartial4 1607155712
theorem b903 : SubtreeBound4 2 4 false p903 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p904 : PartialMachine 4 := unpackPartial4 1607164973
theorem b904 : SubtreeBound4 2 4 false p904 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p921 : PartialMachine 4 := unpackPartial4 1607174234
theorem b921 : SubtreeBound4 2 4 false p921 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p922 : PartialMachine 4 := unpackPartial4 1607183495
theorem b922 : SubtreeBound4 2 4 false p922 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p939 : PartialMachine 4 := unpackPartial4 1615166477
theorem b939 : SubtreeBound4 3 4 false p939 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p940 : PartialMachine 4 := unpackPartial4 1619250578
theorem b940 : SubtreeBound4 3 4 false p940 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p941 : PartialMachine 4 := unpackPartial4 1623334679
theorem b941 : SubtreeBound4 3 4 false p941 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p942 : PartialMachine 4 := unpackPartial4 1627418780
theorem b942 : SubtreeBound4 3 4 false p942 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p943 : PartialMachine 4 := unpackPartial4 1631502881
theorem b943 : SubtreeBound4 4 4 false p943 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p944 : PartialMachine 4 := unpackPartial4 1717269002
theorem b944 : SubtreeBound4 4 4 false p944 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part010

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part012
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part012

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part013
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part013

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part015
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part015

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part017
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part017

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part019
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 6 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part019

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part020
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 6 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part020

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part021
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part021

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part022
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part022

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part023
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part023

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part025
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part025

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part026
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part026

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part027
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part027

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part028
noncomputable def p1 : PartialMachine 4 := unpackPartial4 173481029
theorem b1 : SubtreeBound4 4 4 false p1 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2 : PartialMachine 4 := unpackPartial4 259247150
theorem b2 : SubtreeBound4 4 4 false p2 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p3 : PartialMachine 4 := unpackPartial4 345013271
theorem b3 : SubtreeBound4 4 4 false p3 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p4 : PartialMachine 4 := unpackPartial4 430779392
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p5 : PartialMachine 4 := unpackPartial4 602311634
theorem b5 : SubtreeBound4 4 4 false p5 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p6 : PartialMachine 4 := unpackPartial4 688077755
theorem b6 : SubtreeBound4 4 4 false p6 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p7 : PartialMachine 4 := unpackPartial4 773843876
theorem b7 : SubtreeBound4 4 4 false p7 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p8 : PartialMachine 4 := unpackPartial4 859609997
theorem b8 : SubtreeBound4 4 4 false p8 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p10 : PartialMachine 4 := unpackPartial4 1031160761
theorem b10 : SubtreeBound4 3 4 false p10 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p11 : PartialMachine 4 := unpackPartial4 1031170022
theorem b11 : SubtreeBound4 3 4 false p11 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p12 : PartialMachine 4 := unpackPartial4 1031179283
theorem b12 : SubtreeBound4 3 4 false p12 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p13 : PartialMachine 4 := unpackPartial4 1031188544
theorem b13 : SubtreeBound4 3 4 false p13 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p14 : PartialMachine 4 := unpackPartial4 1031207066
theorem b14 : SubtreeBound4 3 4 false p14 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p15 : PartialMachine 4 := unpackPartial4 1031216327
theorem b15 : SubtreeBound4 3 4 false p15 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p16 : PartialMachine 4 := unpackPartial4 1031225588
theorem b16 : SubtreeBound4 3 4 false p16 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p17 : PartialMachine 4 := unpackPartial4 1031234849
theorem b17 : SubtreeBound4 3 4 false p17 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p18 : PartialMachine 4 := unpackPartial4 1031253371
theorem b18 : SubtreeBound4 3 4 false p18 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p20 : PartialMachine 4 := unpackPartial4 1039430834
theorem b20 : SubtreeBound4 2 4 false p20 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p21 : PartialMachine 4 := unpackPartial4 1043514935
theorem b21 : SubtreeBound4 2 4 false p21 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p22 : PartialMachine 4 := unpackPartial4 1047599036
theorem b22 : SubtreeBound4 2 4 false p22 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p23 : PartialMachine 4 := unpackPartial4 1051683137
theorem b23 : SubtreeBound4 2 4 false p23 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p24 : PartialMachine 4 := unpackPartial4 1059851339
theorem b24 : SubtreeBound4 2 4 false p24 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p25 : PartialMachine 4 := unpackPartial4 1063935440
theorem b25 : SubtreeBound4 2 4 false p25 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p26 : PartialMachine 4 := unpackPartial4 1068019541
theorem b26 : SubtreeBound4 2 4 false p26 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p27 : PartialMachine 4 := unpackPartial4 1072103642
theorem b27 : SubtreeBound4 2 4 false p27 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p28 : PartialMachine 4 := unpackPartial4 1080271844
theorem b28 : SubtreeBound4 2 4 false p28 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p29 : PartialMachine 4 := unpackPartial4 1084355945
theorem b29 : SubtreeBound4 2 4 false p29 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p30 : PartialMachine 4 := unpackPartial4 1088440046
theorem b30 : SubtreeBound4 2 4 false p30 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p47 : PartialMachine 4 := unpackPartial4 1092524147
theorem b47 : SubtreeBound4 2 4 false p47 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p48 : PartialMachine 4 := unpackPartial4 1100692349
theorem b48 : SubtreeBound4 2 4 false p48 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p49 : PartialMachine 4 := unpackPartial4 1104776450
theorem b49 : SubtreeBound4 2 4 false p49 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p50 : PartialMachine 4 := unpackPartial4 1108860551
theorem b50 : SubtreeBound4 2 4 false p50 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p51 : PartialMachine 4 := unpackPartial4 1112944652
theorem b51 : SubtreeBound4 2 4 false p51 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p69 : PartialMachine 4 := unpackPartial4 4633448975
theorem b69 : SubtreeBound4 2 4 false p69 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p70 : PartialMachine 4 := unpackPartial4 6434537516
theorem b70 : SubtreeBound4 2 4 false p70 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p71 : PartialMachine 4 := unpackPartial4 8235626057
theorem b71 : SubtreeBound4 2 4 false p71 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p72 : PartialMachine 4 := unpackPartial4 10036714598
theorem b72 : SubtreeBound4 2 4 false p72 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p73 : PartialMachine 4 := unpackPartial4 13638891680
theorem b73 : SubtreeBound4 2 4 false p73 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p74 : PartialMachine 4 := unpackPartial4 15439980221
theorem b74 : SubtreeBound4 2 4 false p74 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p75 : PartialMachine 4 := unpackPartial4 17241068762
theorem b75 : SubtreeBound4 2 4 false p75 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p76 : PartialMachine 4 := unpackPartial4 19042157303
theorem b76 : SubtreeBound4 2 4 false p76 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p77 : PartialMachine 4 := unpackPartial4 22644334385
theorem b77 : SubtreeBound4 2 4 false p77 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p78 : PartialMachine 4 := unpackPartial4 24445422926
theorem b78 : SubtreeBound4 2 4 false p78 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p95 : PartialMachine 4 := unpackPartial4 26246511467
theorem b95 : SubtreeBound4 2 4 false p95 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p96 : PartialMachine 4 := unpackPartial4 28047600008
theorem b96 : SubtreeBound4 2 4 false p96 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p97 : PartialMachine 4 := unpackPartial4 31649777090
theorem b97 : SubtreeBound4 2 4 false p97 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p98 : PartialMachine 4 := unpackPartial4 33450865631
theorem b98 : SubtreeBound4 2 4 false p98 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p99 : PartialMachine 4 := unpackPartial4 35251954172
theorem b99 : SubtreeBound4 2 4 false p99 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p100 : PartialMachine 4 := unpackPartial4 37053042713
theorem b100 : SubtreeBound4 2 4 false p100 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p117 : PartialMachine 4 := unpackPartial4 1031281154
theorem b117 : SubtreeBound4 3 4 false p117 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p118 : PartialMachine 4 := unpackPartial4 1031299676
theorem b118 : SubtreeBound4 3 4 false p118 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p119 : PartialMachine 4 := unpackPartial4 1031308937
theorem b119 : SubtreeBound4 3 4 false p119 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p120 : PartialMachine 4 := unpackPartial4 1031318198
theorem b120 : SubtreeBound4 3 4 false p120 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p122 : PartialMachine 4 := unpackPartial4 1031327501
theorem b122 : SubtreeBound4 2 4 false p122 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p139 : PartialMachine 4 := unpackPartial4 1031327522
theorem b139 : SubtreeBound4 2 4 false p139 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p156 : PartialMachine 4 := unpackPartial4 1031327543
theorem b156 : SubtreeBound4 2 4 false p156 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p173 : PartialMachine 4 := unpackPartial4 1031327564
theorem b173 : SubtreeBound4 2 4 false p173 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p174 : PartialMachine 4 := unpackPartial4 1031327606
theorem b174 : SubtreeBound4 2 4 false p174 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p175 : PartialMachine 4 := unpackPartial4 1031327627
theorem b175 : SubtreeBound4 2 4 false p175 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p176 : PartialMachine 4 := unpackPartial4 1031327648
theorem b176 : SubtreeBound4 2 4 false p176 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p193 : PartialMachine 4 := unpackPartial4 1031327669
theorem b193 : SubtreeBound4 2 4 false p193 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p210 : PartialMachine 4 := unpackPartial4 1031327711
theorem b210 : SubtreeBound4 2 4 false p210 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p227 : PartialMachine 4 := unpackPartial4 1031327732
theorem b227 : SubtreeBound4 2 4 false p227 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p244 : PartialMachine 4 := unpackPartial4 1031327753
theorem b244 : SubtreeBound4 2 4 false p244 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part028

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part028
noncomputable def p261 : PartialMachine 4 := unpackPartial4 1031327774
theorem b261 : SubtreeBound4 2 4 false p261 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p278 : PartialMachine 4 := unpackPartial4 1031327816
theorem b278 : SubtreeBound4 2 4 false p278 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p279 : PartialMachine 4 := unpackPartial4 1031327837
theorem b279 : SubtreeBound4 2 4 false p279 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p280 : PartialMachine 4 := unpackPartial4 1031327858
theorem b280 : SubtreeBound4 2 4 false p280 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p297 : PartialMachine 4 := unpackPartial4 1031327879
theorem b297 : SubtreeBound4 2 4 false p297 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p315 : PartialMachine 4 := unpackPartial4 1125076562
theorem b315 : SubtreeBound4 3 4 false p315 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p316 : PartialMachine 4 := unpackPartial4 1129160663
theorem b316 : SubtreeBound4 3 4 false p316 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p317 : PartialMachine 4 := unpackPartial4 1133244764
theorem b317 : SubtreeBound4 3 4 false p317 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p318 : PartialMachine 4 := unpackPartial4 1137328865
theorem b318 : SubtreeBound4 3 4 false p318 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p319 : PartialMachine 4 := unpackPartial4 1145497067
theorem b319 : SubtreeBound4 3 4 false p319 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p320 : PartialMachine 4 := unpackPartial4 1149581168
theorem b320 : SubtreeBound4 3 4 false p320 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p321 : PartialMachine 4 := unpackPartial4 1153665269
theorem b321 : SubtreeBound4 3 4 false p321 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p322 : PartialMachine 4 := unpackPartial4 1157749370
theorem b322 : SubtreeBound4 3 4 false p322 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p324 : PartialMachine 4 := unpackPartial4 1165936094
theorem b324 : SubtreeBound4 2 4 false p324 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p325 : PartialMachine 4 := unpackPartial4 1165945355
theorem b325 : SubtreeBound4 2 4 false p325 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p326 : PartialMachine 4 := unpackPartial4 1165954616
theorem b326 : SubtreeBound4 2 4 false p326 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p327 : PartialMachine 4 := unpackPartial4 1165963877
theorem b327 : SubtreeBound4 2 4 false p327 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p328 : PartialMachine 4 := unpackPartial4 1165982399
theorem b328 : SubtreeBound4 2 4 false p328 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p329 : PartialMachine 4 := unpackPartial4 1165991660
theorem b329 : SubtreeBound4 2 4 false p329 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p330 : PartialMachine 4 := unpackPartial4 1166000921
theorem b330 : SubtreeBound4 2 4 false p330 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p331 : PartialMachine 4 := unpackPartial4 1166010182
theorem b331 : SubtreeBound4 2 4 false p331 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p332 : PartialMachine 4 := unpackPartial4 1166028704
theorem b332 : SubtreeBound4 2 4 false p332 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p333 : PartialMachine 4 := unpackPartial4 1166037965
theorem b333 : SubtreeBound4 2 4 false p333 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p334 : PartialMachine 4 := unpackPartial4 1166047226
theorem b334 : SubtreeBound4 2 4 false p334 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p351 : PartialMachine 4 := unpackPartial4 1166056487
theorem b351 : SubtreeBound4 2 4 false p351 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p352 : PartialMachine 4 := unpackPartial4 1166075009
theorem b352 : SubtreeBound4 2 4 false p352 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p353 : PartialMachine 4 := unpackPartial4 1166084270
theorem b353 : SubtreeBound4 2 4 false p353 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p354 : PartialMachine 4 := unpackPartial4 1166093531
theorem b354 : SubtreeBound4 2 4 false p354 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p355 : PartialMachine 4 := unpackPartial4 1166102792
theorem b355 : SubtreeBound4 2 4 false p355 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p372 : PartialMachine 4 := unpackPartial4 1170001673
theorem b372 : SubtreeBound4 3 4 false p372 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p374 : PartialMachine 4 := unpackPartial4 4776262856
theorem b374 : SubtreeBound4 2 4 false p374 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p375 : PartialMachine 4 := unpackPartial4 6577351397
theorem b375 : SubtreeBound4 2 4 false p375 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p376 : PartialMachine 4 := unpackPartial4 8378439938
theorem b376 : SubtreeBound4 2 4 false p376 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p377 : PartialMachine 4 := unpackPartial4 10179528479
theorem b377 : SubtreeBound4 2 4 false p377 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p378 : PartialMachine 4 := unpackPartial4 13781705561
theorem b378 : SubtreeBound4 2 4 false p378 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p379 : PartialMachine 4 := unpackPartial4 15582794102
theorem b379 : SubtreeBound4 2 4 false p379 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p380 : PartialMachine 4 := unpackPartial4 17383882643
theorem b380 : SubtreeBound4 2 4 false p380 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p381 : PartialMachine 4 := unpackPartial4 19184971184
theorem b381 : SubtreeBound4 2 4 false p381 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p382 : PartialMachine 4 := unpackPartial4 22787148266
theorem b382 : SubtreeBound4 2 4 false p382 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p399 : PartialMachine 4 := unpackPartial4 24588236807
theorem b399 : SubtreeBound4 2 4 false p399 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p400 : PartialMachine 4 := unpackPartial4 26389325348
theorem b400 : SubtreeBound4 2 4 false p400 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p401 : PartialMachine 4 := unpackPartial4 28190413889
theorem b401 : SubtreeBound4 2 4 false p401 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p402 : PartialMachine 4 := unpackPartial4 31792590971
theorem b402 : SubtreeBound4 2 4 false p402 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p403 : PartialMachine 4 := unpackPartial4 33593679512
theorem b403 : SubtreeBound4 2 4 false p403 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p404 : PartialMachine 4 := unpackPartial4 35394768053
theorem b404 : SubtreeBound4 2 4 false p404 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p405 : PartialMachine 4 := unpackPartial4 37195856594
theorem b405 : SubtreeBound4 2 4 false p405 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p422 : PartialMachine 4 := unpackPartial4 1178169875
theorem b422 : SubtreeBound4 3 4 false p422 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p423 : PartialMachine 4 := unpackPartial4 1186338077
theorem b423 : SubtreeBound4 3 4 false p423 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p424 : PartialMachine 4 := unpackPartial4 1190422178
theorem b424 : SubtreeBound4 3 4 false p424 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p425 : PartialMachine 4 := unpackPartial4 1194506279
theorem b425 : SubtreeBound4 3 4 false p425 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p427 : PartialMachine 4 := unpackPartial4 1198608902
theorem b427 : SubtreeBound4 2 4 false p427 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p428 : PartialMachine 4 := unpackPartial4 1198618163
theorem b428 : SubtreeBound4 2 4 false p428 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p445 : PartialMachine 4 := unpackPartial4 1198627424
theorem b445 : SubtreeBound4 2 4 false p445 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p462 : PartialMachine 4 := unpackPartial4 1198636685
theorem b462 : SubtreeBound4 2 4 false p462 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p463 : PartialMachine 4 := unpackPartial4 1198655207
theorem b463 : SubtreeBound4 2 4 false p463 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p480 : PartialMachine 4 := unpackPartial4 1198664468
theorem b480 : SubtreeBound4 2 4 false p480 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p481 : PartialMachine 4 := unpackPartial4 1198673729
theorem b481 : SubtreeBound4 2 4 false p481 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p482 : PartialMachine 4 := unpackPartial4 1198682990
theorem b482 : SubtreeBound4 2 4 false p482 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p499 : PartialMachine 4 := unpackPartial4 1198701512
theorem b499 : SubtreeBound4 2 4 false p499 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p500 : PartialMachine 4 := unpackPartial4 1198710773
theorem b500 : SubtreeBound4 2 4 false p500 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part028

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part028
noncomputable def p517 : PartialMachine 4 := unpackPartial4 1198720034
theorem b517 : SubtreeBound4 2 4 false p517 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p534 : PartialMachine 4 := unpackPartial4 1198729295
theorem b534 : SubtreeBound4 2 4 false p534 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p551 : PartialMachine 4 := unpackPartial4 1198747817
theorem b551 : SubtreeBound4 2 4 false p551 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p568 : PartialMachine 4 := unpackPartial4 1198757078
theorem b568 : SubtreeBound4 2 4 false p568 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p569 : PartialMachine 4 := unpackPartial4 1198766339
theorem b569 : SubtreeBound4 2 4 false p569 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p570 : PartialMachine 4 := unpackPartial4 1198775600
theorem b570 : SubtreeBound4 2 4 false p570 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p588 : PartialMachine 4 := unpackPartial4 4804851563
theorem b588 : SubtreeBound4 3 4 false p588 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p589 : PartialMachine 4 := unpackPartial4 6605940104
theorem b589 : SubtreeBound4 3 4 false p589 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p590 : PartialMachine 4 := unpackPartial4 8407028645
theorem b590 : SubtreeBound4 3 4 false p590 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p591 : PartialMachine 4 := unpackPartial4 10208117186
theorem b591 : SubtreeBound4 3 4 false p591 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p592 : PartialMachine 4 := unpackPartial4 13810294268
theorem b592 : SubtreeBound4 3 4 false p592 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p593 : PartialMachine 4 := unpackPartial4 15611382809
theorem b593 : SubtreeBound4 3 4 false p593 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p594 : PartialMachine 4 := unpackPartial4 17412471350
theorem b594 : SubtreeBound4 3 4 false p594 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p595 : PartialMachine 4 := unpackPartial4 19213559891
theorem b595 : SubtreeBound4 3 4 false p595 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p597 : PartialMachine 4 := unpackPartial4 22815755495
theorem b597 : SubtreeBound4 2 4 false p597 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p598 : PartialMachine 4 := unpackPartial4 22815764756
theorem b598 : SubtreeBound4 2 4 false p598 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p599 : PartialMachine 4 := unpackPartial4 22815774017
theorem b599 : SubtreeBound4 2 4 false p599 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p600 : PartialMachine 4 := unpackPartial4 22815783278
theorem b600 : SubtreeBound4 2 4 false p600 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p601 : PartialMachine 4 := unpackPartial4 22815801800
theorem b601 : SubtreeBound4 2 4 false p601 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p602 : PartialMachine 4 := unpackPartial4 22815811061
theorem b602 : SubtreeBound4 2 4 false p602 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p603 : PartialMachine 4 := unpackPartial4 22815820322
theorem b603 : SubtreeBound4 2 4 false p603 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p604 : PartialMachine 4 := unpackPartial4 22815829583
theorem b604 : SubtreeBound4 2 4 false p604 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p605 : PartialMachine 4 := unpackPartial4 22815848105
theorem b605 : SubtreeBound4 2 4 false p605 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p606 : PartialMachine 4 := unpackPartial4 22815857366
theorem b606 : SubtreeBound4 2 4 false p606 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p623 : PartialMachine 4 := unpackPartial4 22815866627
theorem b623 : SubtreeBound4 2 4 false p623 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p624 : PartialMachine 4 := unpackPartial4 22815875888
theorem b624 : SubtreeBound4 2 4 false p624 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p625 : PartialMachine 4 := unpackPartial4 22815894410
theorem b625 : SubtreeBound4 2 4 false p625 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p626 : PartialMachine 4 := unpackPartial4 22815903671
theorem b626 : SubtreeBound4 2 4 false p626 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p627 : PartialMachine 4 := unpackPartial4 22815912932
theorem b627 : SubtreeBound4 2 4 false p627 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p628 : PartialMachine 4 := unpackPartial4 22815922193
theorem b628 : SubtreeBound4 2 4 false p628 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p646 : PartialMachine 4 := unpackPartial4 24624993716
theorem b646 : SubtreeBound4 2 4 false p646 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p647 : PartialMachine 4 := unpackPartial4 24629077817
theorem b647 : SubtreeBound4 2 4 false p647 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p648 : PartialMachine 4 := unpackPartial4 24633161918
theorem b648 : SubtreeBound4 2 4 false p648 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p649 : PartialMachine 4 := unpackPartial4 24637246019
theorem b649 : SubtreeBound4 2 4 false p649 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p650 : PartialMachine 4 := unpackPartial4 24645414221
theorem b650 : SubtreeBound4 2 4 false p650 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p651 : PartialMachine 4 := unpackPartial4 24649498322
theorem b651 : SubtreeBound4 2 4 false p651 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p652 : PartialMachine 4 := unpackPartial4 24653582423
theorem b652 : SubtreeBound4 2 4 false p652 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p653 : PartialMachine 4 := unpackPartial4 24657666524
theorem b653 : SubtreeBound4 2 4 false p653 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p654 : PartialMachine 4 := unpackPartial4 24665834726
theorem b654 : SubtreeBound4 2 4 false p654 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p671 : PartialMachine 4 := unpackPartial4 24669918827
theorem b671 : SubtreeBound4 2 4 false p671 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p672 : PartialMachine 4 := unpackPartial4 24674002928
theorem b672 : SubtreeBound4 2 4 false p672 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p673 : PartialMachine 4 := unpackPartial4 24678087029
theorem b673 : SubtreeBound4 2 4 false p673 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p674 : PartialMachine 4 := unpackPartial4 24686255231
theorem b674 : SubtreeBound4 2 4 false p674 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p675 : PartialMachine 4 := unpackPartial4 24690339332
theorem b675 : SubtreeBound4 2 4 false p675 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p676 : PartialMachine 4 := unpackPartial4 24694423433
theorem b676 : SubtreeBound4 2 4 false p676 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p677 : PartialMachine 4 := unpackPartial4 24698507534
theorem b677 : SubtreeBound4 2 4 false p677 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p694 : PartialMachine 4 := unpackPartial4 26417914055
theorem b694 : SubtreeBound4 3 4 false p694 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p695 : PartialMachine 4 := unpackPartial4 28219002596
theorem b695 : SubtreeBound4 3 4 false p695 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p696 : PartialMachine 4 := unpackPartial4 31821179678
theorem b696 : SubtreeBound4 3 4 false p696 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p697 : PartialMachine 4 := unpackPartial4 33622268219
theorem b697 : SubtreeBound4 3 4 false p697 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p698 : PartialMachine 4 := unpackPartial4 35423356760
theorem b698 : SubtreeBound4 3 4 false p698 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p700 : PartialMachine 4 := unpackPartial4 37232613503
theorem b700 : SubtreeBound4 2 4 false p700 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p701 : PartialMachine 4 := unpackPartial4 37236697604
theorem b701 : SubtreeBound4 2 4 false p701 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p702 : PartialMachine 4 := unpackPartial4 37240781705
theorem b702 : SubtreeBound4 2 4 false p702 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p703 : PartialMachine 4 := unpackPartial4 37244865806
theorem b703 : SubtreeBound4 2 4 false p703 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p704 : PartialMachine 4 := unpackPartial4 37253034008
theorem b704 : SubtreeBound4 2 4 false p704 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p721 : PartialMachine 4 := unpackPartial4 37257118109
theorem b721 : SubtreeBound4 2 4 false p721 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p738 : PartialMachine 4 := unpackPartial4 37261202210
theorem b738 : SubtreeBound4 2 4 false p738 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p739 : PartialMachine 4 := unpackPartial4 37265286311
theorem b739 : SubtreeBound4 2 4 false p739 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p740 : PartialMachine 4 := unpackPartial4 37273454513
theorem b740 : SubtreeBound4 2 4 false p740 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p757 : PartialMachine 4 := unpackPartial4 37277538614
theorem b757 : SubtreeBound4 2 4 false p757 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p758 : PartialMachine 4 := unpackPartial4 37281622715
theorem b758 : SubtreeBound4 2 4 false p758 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p759 : PartialMachine 4 := unpackPartial4 37285706816
theorem b759 : SubtreeBound4 2 4 false p759 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p760 : PartialMachine 4 := unpackPartial4 37293875018
theorem b760 : SubtreeBound4 2 4 false p760 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part028

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part028
noncomputable def p777 : PartialMachine 4 := unpackPartial4 37297959119
theorem b777 : SubtreeBound4 2 4 false p777 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p794 : PartialMachine 4 := unpackPartial4 37302043220
theorem b794 : SubtreeBound4 2 4 false p794 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p795 : PartialMachine 4 := unpackPartial4 37306127321
theorem b795 : SubtreeBound4 2 4 false p795 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p796 : PartialMachine 4 := unpackPartial4 1288440602
theorem b796 : SubtreeBound4 4 4 false p796 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p797 : PartialMachine 4 := unpackPartial4 1459972844
theorem b797 : SubtreeBound4 4 4 false p797 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p798 : PartialMachine 4 := unpackPartial4 1545738965
theorem b798 : SubtreeBound4 4 4 false p798 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p799 : PartialMachine 4 := unpackPartial4 1631505086
theorem b799 : SubtreeBound4 4 4 false p799 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p800 : PartialMachine 4 := unpackPartial4 1717271207
theorem b800 : SubtreeBound4 4 4 false p800 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part028

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part031
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part031

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part033
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part033

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part034
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part034

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part035
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part035

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part037
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part037

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part038
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part038

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part040
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part040

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part041
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part041

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part043
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part043

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part044
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part044

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part046
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part046

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part049
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 6 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part049

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part050
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part050

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part051
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part051

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part052
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part052

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part059
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part059

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part060
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part060

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part066
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 6 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part066

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part067
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 6 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part067

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part072
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part072

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part073
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part073

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part074
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part074

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part080
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part080

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part081
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part081

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part082
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part082

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part084
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 7 1 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part084

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part085
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part085

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part086
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part086

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part088
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part088

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part089
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part089

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part092
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part092

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part094
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part094

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part095
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part095

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part097
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part097

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part098
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part098

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part100
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part100

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part101
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part101

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part104
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part104

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part106
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part106

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part107
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part107

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part109
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part109

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part113
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part113

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part121
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part121

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part122
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part122

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part125
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 6 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part125

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part126
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 6 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part126

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part127
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part127

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part128
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part128

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part131
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part131

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part132
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part132

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part133
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part133

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part139
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part139

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part140
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part140

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part141
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part141

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part143
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part143

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part146
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part146

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part152
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part152

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part155
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part155

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part156
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part156

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part159
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part159

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part162
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part162

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part165
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part165

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part167
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part167

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part183
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 6 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part183

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part184
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 6 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part184

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part189
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part189

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part190
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part190

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part191
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part191

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part197
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part197

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part198
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part198

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part199
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part199

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part010
noncomputable def p20 : PartialMachine 4 := unpackPartial4 1031269688
noncomputable def d20 : SubtreeDB4 := (.node 22644332180 ⟨2,4,false,p29,b29⟩ (.node 13638889475 ⟨2,4,false,p25,b25⟩ (.node 8235623852 ⟨2,4,false,p23,b23⟩ (.node 6434535311 ⟨2,4,false,p22,b22⟩ (.node 4633446770 ⟨2,4,false,p21,b21⟩ .empty .empty) .empty) (.node 10036712393 ⟨2,4,false,p24,b24⟩ .empty .empty)) (.node 17241066557 ⟨2,4,false,p27,b27⟩ (.node 15439978016 ⟨2,4,false,p26,b26⟩ .empty .empty) (.node 19042155098 ⟨2,4,false,p28,b28⟩ .empty .empty))) (.node 31649774885 ⟨2,4,false,p33,b33⟩ (.node 26246509262 ⟨2,4,false,p31,b31⟩ (.node 24445420721 ⟨2,4,false,p30,b30⟩ .empty .empty) (.node 28047597803 ⟨2,4,false,p32,b32⟩ .empty .empty)) (.node 35251951967 ⟨2,4,false,p51,b51⟩ (.node 33450863426 ⟨2,4,false,p34,b34⟩ .empty .empty) (.node 37053040508 ⟨2,4,false,p52,b52⟩ .empty .empty))))
theorem b20 : SubtreeBound4 3 4 false p20 :=
  checkPartition4_sound d20 _ _ _ _ (by decide +kernel)
noncomputable def p71 : PartialMachine 4 := unpackPartial4 1031306732
noncomputable def d71 : SubtreeDB4 := (.node 1080315944 ⟨2,4,false,p80,b80⟩ (.node 1059895439 ⟨2,4,false,p76,b76⟩ (.node 1047643136 ⟨2,4,false,p74,b74⟩ (.node 1043559035 ⟨2,4,false,p73,b73⟩ (.node 1039474934 ⟨2,4,false,p72,b72⟩ .empty .empty) .empty) (.node 1051727237 ⟨2,4,false,p75,b75⟩ .empty .empty)) (.node 1068063641 ⟨2,4,false,p78,b78⟩ (.node 1063979540 ⟨2,4,false,p77,b77⟩ .empty .empty) (.node 1072147742 ⟨2,4,false,p79,b79⟩ .empty .empty))) (.node 1100736449 ⟨2,4,false,p116,b116⟩ (.node 1088484146 ⟨2,4,false,p82,b82⟩ (.node 1084400045 ⟨2,4,false,p81,b81⟩ .empty .empty) (.node 1092568247 ⟨2,4,false,p99,b99⟩ .empty .empty)) (.node 1108904651 ⟨2,4,false,p118,b118⟩ (.node 1104820550 ⟨2,4,false,p117,b117⟩ .empty .empty) (.node 1112988752 ⟨2,4,false,p119,b119⟩ .empty .empty))))
theorem b71 : SubtreeBound4 3 4 false p71 :=
  checkPartition4_sound d71 _ _ _ _ (by decide +kernel)
noncomputable def p137 : PartialMachine 4 := unpackPartial4 1031325254
noncomputable def d137 : SubtreeDB4 := (.node 1031325506 ⟨2,4,false,p210,b210⟩ (.node 1031325401 ⟨2,4,false,p174,b174⟩ (.node 1031325338 ⟨2,4,false,p156,b156⟩ (.node 1031325317 ⟨2,4,false,p155,b155⟩ (.node 1031325296 ⟨2,4,false,p138,b138⟩ .empty .empty) .empty) (.node 1031325359 ⟨2,4,false,p173,b173⟩ .empty .empty)) (.node 1031325443 ⟨2,4,false,p176,b176⟩ (.node 1031325422 ⟨2,4,false,p175,b175⟩ .empty .empty) (.node 1031325464 ⟨2,4,false,p193,b193⟩ .empty .empty))) (.node 1031325611 ⟨2,4,false,p278,b278⟩ (.node 1031325548 ⟨2,4,false,p244,b244⟩ (.node 1031325527 ⟨2,4,false,p227,b227⟩ .empty .empty) (.node 1031325569 ⟨2,4,false,p261,b261⟩ .empty .empty)) (.node 1031325653 ⟨2,4,false,p280,b280⟩ (.node 1031325632 ⟨2,4,false,p279,b279⟩ .empty .empty) (.node 1031325674 ⟨2,4,false,p297,b297⟩ .empty .empty))))
theorem b137 : SubtreeBound4 3 4 false p137 :=
  checkPartition4_sound d137 _ _ _ _ (by decide +kernel)
noncomputable def p324 : PartialMachine 4 := unpackPartial4 22815734768
noncomputable def d324 : SubtreeDB4 := (.node 22815845900 ⟨2,4,false,p333,b333⟩ (.node 22815799595 ⟨2,4,false,p329,b329⟩ (.node 22815771812 ⟨2,4,false,p327,b327⟩ (.node 22815762551 ⟨2,4,false,p326,b326⟩ (.node 22815753290 ⟨2,4,false,p325,b325⟩ .empty .empty) .empty) (.node 22815781073 ⟨2,4,false,p328,b328⟩ .empty .empty)) (.node 22815818117 ⟨2,4,false,p331,b331⟩ (.node 22815808856 ⟨2,4,false,p330,b330⟩ .empty .empty) (.node 22815827378 ⟨2,4,false,p332,b332⟩ .empty .empty))) (.node 22815892205 ⟨2,4,false,p337,b337⟩ (.node 22815864422 ⟨2,4,false,p335,b335⟩ (.node 22815855161 ⟨2,4,false,p334,b334⟩ .empty .empty) (.node 22815873683 ⟨2,4,false,p336,b336⟩ .empty .empty)) (.node 22815910727 ⟨2,4,false,p355,b355⟩ (.node 22815901466 ⟨2,4,false,p338,b338⟩ .empty .empty) (.node 22815919988 ⟨2,4,false,p356,b356⟩ .empty .empty))))
theorem b324 : SubtreeBound4 3 4 false p324 :=
  checkPartition4_sound d324 _ _ _ _ (by decide +kernel)
noncomputable def p377 : PartialMachine 4 := unpackPartial4 33622266014
noncomputable def d377 : SubtreeDB4 := (.node 33671275226 ⟨2,4,false,p386,b386⟩ (.node 33650854721 ⟨2,4,false,p382,b382⟩ (.node 33638602418 ⟨2,4,false,p380,b380⟩ (.node 33634518317 ⟨2,4,false,p379,b379⟩ (.node 33630434216 ⟨2,4,false,p378,b378⟩ .empty .empty) .empty) (.node 33642686519 ⟨2,4,false,p381,b381⟩ .empty .empty)) (.node 33659022923 ⟨2,4,false,p384,b384⟩ (.node 33654938822 ⟨2,4,false,p383,b383⟩ .empty .empty) (.node 33663107024 ⟨2,4,false,p385,b385⟩ .empty .empty))) (.node 33691695731 ⟨2,4,false,p438,b438⟩ (.node 33679443428 ⟨2,4,false,p420,b420⟩ (.node 33675359327 ⟨2,4,false,p403,b403⟩ .empty .empty) (.node 33683527529 ⟨2,4,false,p421,b421⟩ .empty .empty)) (.node 33699863933 ⟨2,4,false,p440,b440⟩ (.node 33695779832 ⟨2,4,false,p439,b439⟩ .empty .empty) (.node 33703948034 ⟨2,4,false,p441,b441⟩ .empty .empty))))
theorem b377 : SubtreeBound4 3 4 false p377 :=
  checkPartition4_sound d377 _ _ _ _ (by decide +kernel)
noncomputable def p443 : PartialMachine 4 := unpackPartial4 37224443096
noncomputable def d443 : SubtreeDB4 := (.node 37273452308 ⟨2,4,false,p500,b500⟩ (.node 37253031803 ⟨2,4,false,p464,b464⟩ (.node 37240779500 ⟨2,4,false,p462,b462⟩ (.node 37236695399 ⟨2,4,false,p461,b461⟩ (.node 37232611298 ⟨2,4,false,p444,b444⟩ .empty .empty) .empty) (.node 37244863601 ⟨2,4,false,p463,b463⟩ .empty .empty)) (.node 37261200005 ⟨2,4,false,p498,b498⟩ (.node 37257115904 ⟨2,4,false,p481,b481⟩ .empty .empty) (.node 37265284106 ⟨2,4,false,p499,b499⟩ .empty .empty))) (.node 37293872813 ⟨2,4,false,p536,b536⟩ (.node 37281620510 ⟨2,4,false,p534,b534⟩ (.node 37277536409 ⟨2,4,false,p517,b517⟩ .empty .empty) (.node 37285704611 ⟨2,4,false,p535,b535⟩ .empty .empty)) (.node 37302041015 ⟨2,4,false,p570,b570⟩ (.node 37297956914 ⟨2,4,false,p553,b553⟩ .empty .empty) (.node 37306125116 ⟨2,4,false,p571,b571⟩ .empty .empty))))
theorem b443 : SubtreeBound4 3 4 false p443 :=
  checkPartition4_sound d443 _ _ _ _ (by decide +kernel)
noncomputable def p583 : PartialMachine 4 := unpackPartial4 1594745972
noncomputable def d583 : SubtreeDB4 := (.node 1594857104 ⟨2,4,false,p592,b592⟩ (.node 1594810799 ⟨2,4,false,p588,b588⟩ (.node 1594783016 ⟨2,4,false,p586,b586⟩ (.node 1594773755 ⟨2,4,false,p585,b585⟩ (.node 1594764494 ⟨2,4,false,p584,b584⟩ .empty .empty) .empty) (.node 1594792277 ⟨2,4,false,p587,b587⟩ .empty .empty)) (.node 1594829321 ⟨2,4,false,p590,b590⟩ (.node 1594820060 ⟨2,4,false,p589,b589⟩ .empty .empty) (.node 1594838582 ⟨2,4,false,p591,b591⟩ .empty .empty))) (.node 1594903409 ⟨2,4,false,p628,b628⟩ (.node 1594875626 ⟨2,4,false,p594,b594⟩ (.node 1594866365 ⟨2,4,false,p593,b593⟩ .empty .empty) (.node 1594884887 ⟨2,4,false,p611,b611⟩ .empty .empty)) (.node 1594921931 ⟨2,4,false,p630,b630⟩ (.node 1594912670 ⟨2,4,false,p629,b629⟩ .empty .empty) (.node 1594931192 ⟨2,4,false,p631,b631⟩ .empty .empty))))
theorem b583 : SubtreeBound4 3 4 false p583 :=
  checkPartition4_sound d583 _ _ _ _ (by decide +kernel)
noncomputable def p648 : PartialMachine 4 := unpackPartial4 1598830073
noncomputable def d648 : SubtreeDB4 := (.node 1598941205 ⟨2,4,false,p689,b689⟩ (.node 1598894900 ⟨2,4,false,p685,b685⟩ (.node 1598867117 ⟨2,4,false,p667,b667⟩ (.node 1598857856 ⟨2,4,false,p666,b666⟩ (.node 1598848595 ⟨2,4,false,p649,b649⟩ .empty .empty) .empty) (.node 1598876378 ⟨2,4,false,p668,b668⟩ .empty .empty)) (.node 1598913422 ⟨2,4,false,p687,b687⟩ (.node 1598904161 ⟨2,4,false,p686,b686⟩ .empty .empty) (.node 1598922683 ⟨2,4,false,p688,b688⟩ .empty .empty))) (.node 1598987510 ⟨2,4,false,p725,b725⟩ (.node 1598959727 ⟨2,4,false,p707,b707⟩ (.node 1598950466 ⟨2,4,false,p706,b706⟩ .empty .empty) (.node 1598968988 ⟨2,4,false,p708,b708⟩ .empty .empty)) (.node 1599006032 ⟨2,4,false,p743,b743⟩ (.node 1598996771 ⟨2,4,false,p742,b742⟩ .empty .empty) (.node 1599015293 ⟨2,4,false,p744,b744⟩ .empty .empty))))
theorem b648 : SubtreeBound4 3 4 false p648 :=
  checkPartition4_sound d648 _ _ _ _ (by decide +kernel)
noncomputable def p761 : PartialMachine 4 := unpackPartial4 1602914174
noncomputable def d761 : SubtreeDB4 := (.node 23215976666 ⟨2,4,false,p770,b770⟩ (.node 14210533961 ⟨2,4,false,p766,b766⟩ (.node 8807268338 ⟨2,4,false,p764,b764⟩ (.node 7006179797 ⟨2,4,false,p763,b763⟩ (.node 5205091256 ⟨2,4,false,p762,b762⟩ .empty .empty) .empty) (.node 10608356879 ⟨2,4,false,p765,b765⟩ .empty .empty)) (.node 17812711043 ⟨2,4,false,p768,b768⟩ (.node 16011622502 ⟨2,4,false,p767,b767⟩ .empty .empty) (.node 19613799584 ⟨2,4,false,p769,b769⟩ .empty .empty))) (.node 32221419371 ⟨2,4,false,p822,b822⟩ (.node 26818153748 ⟨2,4,false,p804,b804⟩ (.node 25017065207 ⟨2,4,false,p787,b787⟩ .empty .empty) (.node 28619242289 ⟨2,4,false,p805,b805⟩ .empty .empty)) (.node 35823596453 ⟨2,4,false,p824,b824⟩ (.node 34022507912 ⟨2,4,false,p823,b823⟩ .empty .empty) (.node 37624684994 ⟨2,4,false,p825,b825⟩ .empty .empty))))
theorem b761 : SubtreeBound4 3 4 false p761 :=
  checkPartition4_sound d761 _ _ _ _ (by decide +kernel)
noncomputable def p826 : PartialMachine 4 := unpackPartial4 1606998275
noncomputable def d826 : SubtreeDB4 := (.node 1607109407 ⟨2,4,false,p867,b867⟩ (.node 1607063102 ⟨2,4,false,p863,b863⟩ (.node 1607035319 ⟨2,4,false,p845,b845⟩ (.node 1607026058 ⟨2,4,false,p844,b844⟩ (.node 1607016797 ⟨2,4,false,p827,b827⟩ .empty .empty) .empty) (.node 1607044580 ⟨2,4,false,p846,b846⟩ .empty .empty)) (.node 1607081624 ⟨2,4,false,p865,b865⟩ (.node 1607072363 ⟨2,4,false,p864,b864⟩ .empty .empty) (.node 1607090885 ⟨2,4,false,p866,b866⟩ .empty .empty))) (.node 1607155712 ⟨2,4,false,p903,b903⟩ (.node 1607127929 ⟨2,4,false,p885,b885⟩ (.node 1607118668 ⟨2,4,false,p884,b884⟩ .empty .empty) (.node 1607137190 ⟨2,4,false,p886,b886⟩ .empty .empty)) (.node 1607174234 ⟨2,4,false,p921,b921⟩ (.node 1607164973 ⟨2,4,false,p904,b904⟩ .empty .empty) (.node 1607183495 ⟨2,4,false,p922,b922⟩ .empty .empty))))
theorem b826 : SubtreeBound4 3 4 false p826 :=
  checkPartition4_sound d826 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part010

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part028
noncomputable def p19 : PartialMachine 4 := unpackPartial4 1031262632
noncomputable def d19 : SubtreeDB4 := (.node 1080271844 ⟨2,4,false,p28,b28⟩ (.node 1059851339 ⟨2,4,false,p24,b24⟩ (.node 1047599036 ⟨2,4,false,p22,b22⟩ (.node 1043514935 ⟨2,4,false,p21,b21⟩ (.node 1039430834 ⟨2,4,false,p20,b20⟩ .empty .empty) .empty) (.node 1051683137 ⟨2,4,false,p23,b23⟩ .empty .empty)) (.node 1068019541 ⟨2,4,false,p26,b26⟩ (.node 1063935440 ⟨2,4,false,p25,b25⟩ .empty .empty) (.node 1072103642 ⟨2,4,false,p27,b27⟩ .empty .empty))) (.node 1100692349 ⟨2,4,false,p48,b48⟩ (.node 1088440046 ⟨2,4,false,p30,b30⟩ (.node 1084355945 ⟨2,4,false,p29,b29⟩ .empty .empty) (.node 1092524147 ⟨2,4,false,p47,b47⟩ .empty .empty)) (.node 1108860551 ⟨2,4,false,p50,b50⟩ (.node 1104776450 ⟨2,4,false,p49,b49⟩ .empty .empty) (.node 1112944652 ⟨2,4,false,p51,b51⟩ .empty .empty))))
theorem b19 : SubtreeBound4 3 4 false p19 :=
  checkPartition4_sound d19 _ _ _ _ (by decide +kernel)
noncomputable def p68 : PartialMachine 4 := unpackPartial4 1031271893
noncomputable def d68 : SubtreeDB4 := (.node 22644334385 ⟨2,4,false,p77,b77⟩ (.node 13638891680 ⟨2,4,false,p73,b73⟩ (.node 8235626057 ⟨2,4,false,p71,b71⟩ (.node 6434537516 ⟨2,4,false,p70,b70⟩ (.node 4633448975 ⟨2,4,false,p69,b69⟩ .empty .empty) .empty) (.node 10036714598 ⟨2,4,false,p72,b72⟩ .empty .empty)) (.node 17241068762 ⟨2,4,false,p75,b75⟩ (.node 15439980221 ⟨2,4,false,p74,b74⟩ .empty .empty) (.node 19042157303 ⟨2,4,false,p76,b76⟩ .empty .empty))) (.node 31649777090 ⟨2,4,false,p97,b97⟩ (.node 26246511467 ⟨2,4,false,p95,b95⟩ (.node 24445422926 ⟨2,4,false,p78,b78⟩ .empty .empty) (.node 28047600008 ⟨2,4,false,p96,b96⟩ .empty .empty)) (.node 35251954172 ⟨2,4,false,p99,b99⟩ (.node 33450865631 ⟨2,4,false,p98,b98⟩ .empty .empty) (.node 37053042713 ⟨2,4,false,p100,b100⟩ .empty .empty))))
theorem b68 : SubtreeBound4 3 4 false p68 :=
  checkPartition4_sound d68 _ _ _ _ (by decide +kernel)
noncomputable def p121 : PartialMachine 4 := unpackPartial4 1031327459
noncomputable def d121 : SubtreeDB4 := (.node 1031327711 ⟨2,4,false,p210,b210⟩ (.node 1031327606 ⟨2,4,false,p174,b174⟩ (.node 1031327543 ⟨2,4,false,p156,b156⟩ (.node 1031327522 ⟨2,4,false,p139,b139⟩ (.node 1031327501 ⟨2,4,false,p122,b122⟩ .empty .empty) .empty) (.node 1031327564 ⟨2,4,false,p173,b173⟩ .empty .empty)) (.node 1031327648 ⟨2,4,false,p176,b176⟩ (.node 1031327627 ⟨2,4,false,p175,b175⟩ .empty .empty) (.node 1031327669 ⟨2,4,false,p193,b193⟩ .empty .empty))) (.node 1031327816 ⟨2,4,false,p278,b278⟩ (.node 1031327753 ⟨2,4,false,p244,b244⟩ (.node 1031327732 ⟨2,4,false,p227,b227⟩ .empty .empty) (.node 1031327774 ⟨2,4,false,p261,b261⟩ .empty .empty)) (.node 1031327858 ⟨2,4,false,p280,b280⟩ (.node 1031327837 ⟨2,4,false,p279,b279⟩ .empty .empty) (.node 1031327879 ⟨2,4,false,p297,b297⟩ .empty .empty))))
theorem b121 : SubtreeBound4 3 4 false p121 :=
  checkPartition4_sound d121 _ _ _ _ (by decide +kernel)
noncomputable def p323 : PartialMachine 4 := unpackPartial4 1165917572
noncomputable def d323 : SubtreeDB4 := (.node 1166028704 ⟨2,4,false,p332,b332⟩ (.node 1165982399 ⟨2,4,false,p328,b328⟩ (.node 1165954616 ⟨2,4,false,p326,b326⟩ (.node 1165945355 ⟨2,4,false,p325,b325⟩ (.node 1165936094 ⟨2,4,false,p324,b324⟩ .empty .empty) .empty) (.node 1165963877 ⟨2,4,false,p327,b327⟩ .empty .empty)) (.node 1166000921 ⟨2,4,false,p330,b330⟩ (.node 1165991660 ⟨2,4,false,p329,b329⟩ .empty .empty) (.node 1166010182 ⟨2,4,false,p331,b331⟩ .empty .empty))) (.node 1166075009 ⟨2,4,false,p352,b352⟩ (.node 1166047226 ⟨2,4,false,p334,b334⟩ (.node 1166037965 ⟨2,4,false,p333,b333⟩ .empty .empty) (.node 1166056487 ⟨2,4,false,p351,b351⟩ .empty .empty)) (.node 1166093531 ⟨2,4,false,p354,b354⟩ (.node 1166084270 ⟨2,4,false,p353,b353⟩ .empty .empty) (.node 1166102792 ⟨2,4,false,p355,b355⟩ .empty .empty))))
theorem b323 : SubtreeBound4 3 4 false p323 :=
  checkPartition4_sound d323 _ _ _ _ (by decide +kernel)
noncomputable def p373 : PartialMachine 4 := unpackPartial4 1174085774
noncomputable def d373 : SubtreeDB4 := (.node 22787148266 ⟨2,4,false,p382,b382⟩ (.node 13781705561 ⟨2,4,false,p378,b378⟩ (.node 8378439938 ⟨2,4,false,p376,b376⟩ (.node 6577351397 ⟨2,4,false,p375,b375⟩ (.node 4776262856 ⟨2,4,false,p374,b374⟩ .empty .empty) .empty) (.node 10179528479 ⟨2,4,false,p377,b377⟩ .empty .empty)) (.node 17383882643 ⟨2,4,false,p380,b380⟩ (.node 15582794102 ⟨2,4,false,p379,b379⟩ .empty .empty) (.node 19184971184 ⟨2,4,false,p381,b381⟩ .empty .empty))) (.node 31792590971 ⟨2,4,false,p402,b402⟩ (.node 26389325348 ⟨2,4,false,p400,b400⟩ (.node 24588236807 ⟨2,4,false,p399,b399⟩ .empty .empty) (.node 28190413889 ⟨2,4,false,p401,b401⟩ .empty .empty)) (.node 35394768053 ⟨2,4,false,p404,b404⟩ (.node 33593679512 ⟨2,4,false,p403,b403⟩ .empty .empty) (.node 37195856594 ⟨2,4,false,p405,b405⟩ .empty .empty))))
theorem b373 : SubtreeBound4 3 4 false p373 :=
  checkPartition4_sound d373 _ _ _ _ (by decide +kernel)
noncomputable def p426 : PartialMachine 4 := unpackPartial4 1198590380
noncomputable def d426 : SubtreeDB4 := (.node 1198701512 ⟨2,4,false,p499,b499⟩ (.node 1198655207 ⟨2,4,false,p463,b463⟩ (.node 1198627424 ⟨2,4,false,p445,b445⟩ (.node 1198618163 ⟨2,4,false,p428,b428⟩ (.node 1198608902 ⟨2,4,false,p427,b427⟩ .empty .empty) .empty) (.node 1198636685 ⟨2,4,false,p462,b462⟩ .empty .empty)) (.node 1198673729 ⟨2,4,false,p481,b481⟩ (.node 1198664468 ⟨2,4,false,p480,b480⟩ .empty .empty) (.node 1198682990 ⟨2,4,false,p482,b482⟩ .empty .empty))) (.node 1198747817 ⟨2,4,false,p551,b551⟩ (.node 1198720034 ⟨2,4,false,p517,b517⟩ (.node 1198710773 ⟨2,4,false,p500,b500⟩ .empty .empty) (.node 1198729295 ⟨2,4,false,p534,b534⟩ .empty .empty)) (.node 1198766339 ⟨2,4,false,p569,b569⟩ (.node 1198757078 ⟨2,4,false,p568,b568⟩ .empty .empty) (.node 1198775600 ⟨2,4,false,p570,b570⟩ .empty .empty))))
theorem b426 : SubtreeBound4 3 4 false p426 :=
  checkPartition4_sound d426 _ _ _ _ (by decide +kernel)
noncomputable def p596 : PartialMachine 4 := unpackPartial4 22815736973
noncomputable def d596 : SubtreeDB4 := (.node 22815848105 ⟨2,4,false,p605,b605⟩ (.node 22815801800 ⟨2,4,false,p601,b601⟩ (.node 22815774017 ⟨2,4,false,p599,b599⟩ (.node 22815764756 ⟨2,4,false,p598,b598⟩ (.node 22815755495 ⟨2,4,false,p597,b597⟩ .empty .empty) .empty) (.node 22815783278 ⟨2,4,false,p600,b600⟩ .empty .empty)) (.node 22815820322 ⟨2,4,false,p603,b603⟩ (.node 22815811061 ⟨2,4,false,p602,b602⟩ .empty .empty) (.node 22815829583 ⟨2,4,false,p604,b604⟩ .empty .empty))) (.node 22815894410 ⟨2,4,false,p625,b625⟩ (.node 22815866627 ⟨2,4,false,p623,b623⟩ (.node 22815857366 ⟨2,4,false,p606,b606⟩ .empty .empty) (.node 22815875888 ⟨2,4,false,p624,b624⟩ .empty .empty)) (.node 22815912932 ⟨2,4,false,p627,b627⟩ (.node 22815903671 ⟨2,4,false,p626,b626⟩ .empty .empty) (.node 22815922193 ⟨2,4,false,p628,b628⟩ .empty .empty))))
theorem b596 : SubtreeBound4 3 4 false p596 :=
  checkPartition4_sound d596 _ _ _ _ (by decide +kernel)
noncomputable def p645 : PartialMachine 4 := unpackPartial4 24616825514
noncomputable def d645 : SubtreeDB4 := (.node 24665834726 ⟨2,4,false,p654,b654⟩ (.node 24645414221 ⟨2,4,false,p650,b650⟩ (.node 24633161918 ⟨2,4,false,p648,b648⟩ (.node 24629077817 ⟨2,4,false,p647,b647⟩ (.node 24624993716 ⟨2,4,false,p646,b646⟩ .empty .empty) .empty) (.node 24637246019 ⟨2,4,false,p649,b649⟩ .empty .empty)) (.node 24653582423 ⟨2,4,false,p652,b652⟩ (.node 24649498322 ⟨2,4,false,p651,b651⟩ .empty .empty) (.node 24657666524 ⟨2,4,false,p653,b653⟩ .empty .empty))) (.node 24686255231 ⟨2,4,false,p674,b674⟩ (.node 24674002928 ⟨2,4,false,p672,b672⟩ (.node 24669918827 ⟨2,4,false,p671,b671⟩ .empty .empty) (.node 24678087029 ⟨2,4,false,p673,b673⟩ .empty .empty)) (.node 24694423433 ⟨2,4,false,p676,b676⟩ (.node 24690339332 ⟨2,4,false,p675,b675⟩ .empty .empty) (.node 24698507534 ⟨2,4,false,p677,b677⟩ .empty .empty))))
theorem b645 : SubtreeBound4 3 4 false p645 :=
  checkPartition4_sound d645 _ _ _ _ (by decide +kernel)
noncomputable def p699 : PartialMachine 4 := unpackPartial4 37224445301
noncomputable def d699 : SubtreeDB4 := (.node 37273454513 ⟨2,4,false,p740,b740⟩ (.node 37253034008 ⟨2,4,false,p704,b704⟩ (.node 37240781705 ⟨2,4,false,p702,b702⟩ (.node 37236697604 ⟨2,4,false,p701,b701⟩ (.node 37232613503 ⟨2,4,false,p700,b700⟩ .empty .empty) .empty) (.node 37244865806 ⟨2,4,false,p703,b703⟩ .empty .empty)) (.node 37261202210 ⟨2,4,false,p738,b738⟩ (.node 37257118109 ⟨2,4,false,p721,b721⟩ .empty .empty) (.node 37265286311 ⟨2,4,false,p739,b739⟩ .empty .empty))) (.node 37293875018 ⟨2,4,false,p760,b760⟩ (.node 37281622715 ⟨2,4,false,p758,b758⟩ (.node 37277538614 ⟨2,4,false,p757,b757⟩ .empty .empty) (.node 37285706816 ⟨2,4,false,p759,b759⟩ .empty .empty)) (.node 37302043220 ⟨2,4,false,p794,b794⟩ (.node 37297959119 ⟨2,4,false,p777,b777⟩ .empty .empty) (.node 37306127321 ⟨2,4,false,p795,b795⟩ .empty .empty))))
theorem b699 : SubtreeBound4 3 4 false p699 :=
  checkPartition4_sound d699 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part028

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part010
noncomputable def p9 : PartialMachine 4 := unpackPartial4 1031140034
noncomputable def d9 : SubtreeDB4 := (.node 1031251166 ⟨3,4,false,p18,b18⟩ (.node 1031204861 ⟨3,4,false,p14,b14⟩ (.node 1031177078 ⟨3,4,false,p12,b12⟩ (.node 1031167817 ⟨3,4,false,p11,b11⟩ (.node 1031158556 ⟨3,4,false,p10,b10⟩ .empty .empty) .empty) (.node 1031186339 ⟨3,4,false,p13,b13⟩ .empty .empty)) (.node 1031223383 ⟨3,4,false,p16,b16⟩ (.node 1031214122 ⟨3,4,false,p15,b15⟩ .empty .empty) (.node 1031232644 ⟨3,4,false,p17,b17⟩ .empty .empty))) (.node 1031297471 ⟨3,4,false,p70,b70⟩ (.node 1031269688 ⟨3,4,false,p20,b20⟩ (.node 1031260427 ⟨3,4,false,p19,b19⟩ .empty .empty) (.node 1031278949 ⟨3,4,false,p69,b69⟩ .empty .empty)) (.node 1031315993 ⟨3,4,false,p136,b136⟩ (.node 1031306732 ⟨3,4,false,p71,b71⟩ .empty .empty) (.node 1031325254 ⟨3,4,false,p137,b137⟩ .empty .empty))))
theorem b9 : SubtreeBound4 4 4 false p9 :=
  checkPartition4_sound d9 _ _ _ _ (by decide +kernel)
noncomputable def p315 : PartialMachine 4 := unpackPartial4 1202672276
noncomputable def d315 : SubtreeDB4 := (.node 22815734768 ⟨3,4,false,p324,b324⟩ (.node 13810292063 ⟨3,4,false,p320,b320⟩ (.node 8407026440 ⟨3,4,false,p318,b318⟩ (.node 6605937899 ⟨3,4,false,p317,b317⟩ (.node 4804849358 ⟨3,4,false,p316,b316⟩ .empty .empty) .empty) (.node 10208114981 ⟨3,4,false,p319,b319⟩ .empty .empty)) (.node 17412469145 ⟨3,4,false,p322,b322⟩ (.node 15611380604 ⟨3,4,false,p321,b321⟩ .empty .empty) (.node 19213557686 ⟨3,4,false,p323,b323⟩ .empty .empty))) (.node 31821177473 ⟨3,4,false,p376,b376⟩ (.node 26417911850 ⟨3,4,false,p374,b374⟩ (.node 24616823309 ⟨3,4,false,p373,b373⟩ .empty .empty) (.node 28219000391 ⟨3,4,false,p375,b375⟩ .empty .empty)) (.node 35423354555 ⟨3,4,false,p442,b442⟩ (.node 33622266014 ⟨3,4,false,p377,b377⟩ .empty .empty) (.node 37224443096 ⟨3,4,false,p443,b443⟩ .empty .empty))))
theorem b315 : SubtreeBound4 4 4 false p315 :=
  checkPartition4_sound d315 _ _ _ _ (by decide +kernel)
noncomputable def p574 : PartialMachine 4 := unpackPartial4 1545736760
noncomputable def d574 : SubtreeDB4 := (.node 1594745972 ⟨3,4,false,p583,b583⟩ (.node 1574325467 ⟨3,4,false,p579,b579⟩ (.node 1562073164 ⟨3,4,false,p577,b577⟩ (.node 1557989063 ⟨3,4,false,p576,b576⟩ (.node 1553904962 ⟨3,4,false,p575,b575⟩ .empty .empty) .empty) (.node 1566157265 ⟨3,4,false,p578,b578⟩ .empty .empty)) (.node 1582493669 ⟨3,4,false,p581,b581⟩ (.node 1578409568 ⟨3,4,false,p580,b580⟩ .empty .empty) (.node 1586577770 ⟨3,4,false,p582,b582⟩ .empty .empty))) (.node 1615166477 ⟨3,4,false,p939,b939⟩ (.node 1602914174 ⟨3,4,false,p761,b761⟩ (.node 1598830073 ⟨3,4,false,p648,b648⟩ .empty .empty) (.node 1606998275 ⟨3,4,false,p826,b826⟩ .empty .empty)) (.node 1623334679 ⟨3,4,false,p941,b941⟩ (.node 1619250578 ⟨3,4,false,p940,b940⟩ .empty .empty) (.node 1627418780 ⟨3,4,false,p942,b942⟩ .empty .empty))))
theorem b574 : SubtreeBound4 4 4 false p574 :=
  checkPartition4_sound d574 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part010

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part028
noncomputable def p9 : PartialMachine 4 := unpackPartial4 1031142239
noncomputable def d9 : SubtreeDB4 := (.node 1031253371 ⟨3,4,false,p18,b18⟩ (.node 1031207066 ⟨3,4,false,p14,b14⟩ (.node 1031179283 ⟨3,4,false,p12,b12⟩ (.node 1031170022 ⟨3,4,false,p11,b11⟩ (.node 1031160761 ⟨3,4,false,p10,b10⟩ .empty .empty) .empty) (.node 1031188544 ⟨3,4,false,p13,b13⟩ .empty .empty)) (.node 1031225588 ⟨3,4,false,p16,b16⟩ (.node 1031216327 ⟨3,4,false,p15,b15⟩ .empty .empty) (.node 1031234849 ⟨3,4,false,p17,b17⟩ .empty .empty))) (.node 1031299676 ⟨3,4,false,p118,b118⟩ (.node 1031271893 ⟨3,4,false,p68,b68⟩ (.node 1031262632 ⟨3,4,false,p19,b19⟩ .empty .empty) (.node 1031281154 ⟨3,4,false,p117,b117⟩ .empty .empty)) (.node 1031318198 ⟨3,4,false,p120,b120⟩ (.node 1031308937 ⟨3,4,false,p119,b119⟩ .empty .empty) (.node 1031327459 ⟨3,4,false,p121,b121⟩ .empty .empty))))
theorem b9 : SubtreeBound4 4 4 false p9 :=
  checkPartition4_sound d9 _ _ _ _ (by decide +kernel)
noncomputable def p314 : PartialMachine 4 := unpackPartial4 1116908360
noncomputable def d314 : SubtreeDB4 := (.node 1165917572 ⟨3,4,false,p323,b323⟩ (.node 1145497067 ⟨3,4,false,p319,b319⟩ (.node 1133244764 ⟨3,4,false,p317,b317⟩ (.node 1129160663 ⟨3,4,false,p316,b316⟩ (.node 1125076562 ⟨3,4,false,p315,b315⟩ .empty .empty) .empty) (.node 1137328865 ⟨3,4,false,p318,b318⟩ .empty .empty)) (.node 1153665269 ⟨3,4,false,p321,b321⟩ (.node 1149581168 ⟨3,4,false,p320,b320⟩ .empty .empty) (.node 1157749370 ⟨3,4,false,p322,b322⟩ .empty .empty))) (.node 1186338077 ⟨3,4,false,p423,b423⟩ (.node 1174085774 ⟨3,4,false,p373,b373⟩ (.node 1170001673 ⟨3,4,false,p372,b372⟩ .empty .empty) (.node 1178169875 ⟨3,4,false,p422,b422⟩ .empty .empty)) (.node 1194506279 ⟨3,4,false,p425,b425⟩ (.node 1190422178 ⟨3,4,false,p424,b424⟩ .empty .empty) (.node 1198590380 ⟨3,4,false,p426,b426⟩ .empty .empty))))
theorem b314 : SubtreeBound4 4 4 false p314 :=
  checkPartition4_sound d314 _ _ _ _ (by decide +kernel)
noncomputable def p587 : PartialMachine 4 := unpackPartial4 1202674481
noncomputable def d587 : SubtreeDB4 := (.node 22815736973 ⟨3,4,false,p596,b596⟩ (.node 13810294268 ⟨3,4,false,p592,b592⟩ (.node 8407028645 ⟨3,4,false,p590,b590⟩ (.node 6605940104 ⟨3,4,false,p589,b589⟩ (.node 4804851563 ⟨3,4,false,p588,b588⟩ .empty .empty) .empty) (.node 10208117186 ⟨3,4,false,p591,b591⟩ .empty .empty)) (.node 17412471350 ⟨3,4,false,p594,b594⟩ (.node 15611382809 ⟨3,4,false,p593,b593⟩ .empty .empty) (.node 19213559891 ⟨3,4,false,p595,b595⟩ .empty .empty))) (.node 31821179678 ⟨3,4,false,p696,b696⟩ (.node 26417914055 ⟨3,4,false,p694,b694⟩ (.node 24616825514 ⟨3,4,false,p645,b645⟩ .empty .empty) (.node 28219002596 ⟨3,4,false,p695,b695⟩ .empty .empty)) (.node 35423356760 ⟨3,4,false,p698,b698⟩ (.node 33622268219 ⟨3,4,false,p697,b697⟩ .empty .empty) (.node 37224445301 ⟨3,4,false,p699,b699⟩ .empty .empty))))
theorem b587 : SubtreeBound4 4 4 false p587 :=
  checkPartition4_sound d587 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part028

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part010
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1946582
noncomputable def d0 : SubtreeDB4 := (.node 1031140034 ⟨4,4,false,p9,b9⟩ (.node 602309429 ⟨4,4,false,p5,b5⟩ (.node 345011066 ⟨4,4,false,p3,b3⟩ (.node 259244945 ⟨4,4,false,p2,b2⟩ (.node 173478824 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 430777187 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 773841671 ⟨4,4,false,p7,b7⟩ (.node 688075550 ⟨4,4,false,p6,b6⟩ .empty .empty) (.node 859607792 ⟨4,4,false,p8,b8⟩ .empty .empty))) (.node 1459970639 ⟨4,4,false,p573,b573⟩ (.node 1202672276 ⟨4,4,false,p315,b315⟩ (.node 1116906155 ⟨4,4,false,p314,b314⟩ .empty .empty) (.node 1288438397 ⟨4,4,false,p572,b572⟩ .empty .empty)) (.node 1631502881 ⟨4,4,false,p943,b943⟩ (.node 1545736760 ⟨4,4,false,p574,b574⟩ .empty .empty) (.node 1717269002 ⟨4,4,false,p944,b944⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part010

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part028
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1948787
noncomputable def d0 : SubtreeDB4 := (.node 1031142239 ⟨4,4,false,p9,b9⟩ (.node 602311634 ⟨4,4,false,p5,b5⟩ (.node 345013271 ⟨4,4,false,p3,b3⟩ (.node 259247150 ⟨4,4,false,p2,b2⟩ (.node 173481029 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 430779392 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 773843876 ⟨4,4,false,p7,b7⟩ (.node 688077755 ⟨4,4,false,p6,b6⟩ .empty .empty) (.node 859609997 ⟨4,4,false,p8,b8⟩ .empty .empty))) (.node 1459972844 ⟨4,4,false,p797,b797⟩ (.node 1202674481 ⟨4,4,false,p587,b587⟩ (.node 1116908360 ⟨4,4,false,p314,b314⟩ .empty .empty) (.node 1288440602 ⟨4,4,false,p796,b796⟩ .empty .empty)) (.node 1631505086 ⟨4,4,false,p799,b799⟩ (.node 1545738965 ⟨4,4,false,p798,b798⟩ .empty .empty) (.node 1717271207 ⟨4,4,false,p800,b800⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part028

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part010
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 4 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part010

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part028
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 4 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part028
