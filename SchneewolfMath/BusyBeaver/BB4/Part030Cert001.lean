import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part030
noncomputable def c175M : Machine 4 := unpackMachine4 766859287
noncomputable def c175tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x988baed7c4c622ebb5f13aa800ab748eaa002add00048baed7c0012014b5913aa8002b7400000000402b6680001004eaa00014223aa8002b74
noncomputable def c175tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8eaa0175d6755b0002eb50274002bb553aa805d7598c62aebb5f000000022010012aebb5f0098abaed7c4c62aebb5f00038002911
noncomputable def c175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411770604924) c175tll c175tlr
noncomputable def c175trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd56c0001aac0000a594830001d77d20f55b000068b02742ebbf5931d0baefd600000110e080000052c9e0000aebbe9a31d0baefd6
noncomputable def c175trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8c63d77e3ac004f5df8eb0263d77e3ad318f5df8eb4c740576aee31d015dabb4c740176aee31d005dabb02740576aec09d0002acb
noncomputable def c175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42144750267) c175trl c175trr
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1209390953) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x2ba01740292bae175c00280010000), (unpackWindows 11 3 5 0x118e931d013ad56d1d553aac6314c6204c40048000), c175t⟩
theorem c175tll_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tll.values = true := by
  decide +kernel
theorem c175tlr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tlr.values = true := by
  decide +kernel
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411770604924) c175tll c175tlr (by decide +kernel) c175tll_closed c175tlr_closed
theorem c175trl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trl.values = true := by
  decide +kernel
theorem c175trr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175trr.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42144750267) c175trl c175trr (by decide +kernel) c175trl_closed c175trr_closed
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 2) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1209390953) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 766875287
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f400010c004f00c0000330000c033f00c
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cc30f33c3cfc033000c8003e300cc00f3
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 2) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 766731427
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc0d00c803e30f00010003000f000c01
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 766747427
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300d3c03400010c00730010c0f0f03c00000f000fc003f03c
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cc00f30c3ccf0f3000f8c03e000c8c032f00cbc03e
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 2) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 766771427
noncomputable def c179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf80f30034c0d00c8c3c0007c000000c0000f0c01
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c179t⟩
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  decide +kernel
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 766779427
noncomputable def c180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc0d00c803e0004c010003c0030f000d
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c180t⟩
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  decide +kernel
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 766787427
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3303403200f80010003c0030f0c01
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 766851427
noncomputable def c182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc3d00c803e03f00010003c0030f0c01
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c182t⟩
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  decide +kernel
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 766859427
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c04f3c0004c01f303fc00003c00fc00c3c
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc33200f833e3cf40fd0f04fc130f4032
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 8446723447
noncomputable def c184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf3e03cc03ef30403230f8f013007c013cf00000c00c3c0007f01
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c184t⟩
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  decide +kernel
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 9726723447
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf3e03cc03ef30403230f8f01f004301000400030f0f3c3007f01
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 11006723447
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1f004f01fc040010000c3c3cf0c01
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3e03ccc3e00c833200f833e
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 21246723447
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf013007c010c04f3c00003c030f0001
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e03cc03ef307fc100c8c3e
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 22526723447
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf304f01fc04cc10004c010000c3c3cf3c01
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc33e3cf80f30cc803e3f07fc100c8c3e
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 21246723467
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffc1ffc07f3c103c043c01ff0043f010c00403fc00004303c000000fc00f0f3f001
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff0c3fc3cff0f3f8ff3e0c3f800f3030f8003e3c0f8fc323c0c80c323fcc8fc3e
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 2) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 23806723467
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfbf001000c8f0320fff0000100000303c0cff03001
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc0ff30c3fc33ff03ff8fffe3c3f803fe3cff800f3
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 2) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 25086723467
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30fbc0100cbc323ff00010000c3c33f0c01
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcc0fff3fbffe03cccff
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 766747487
noncomputable def c192tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00d0c00730013c037f03c00003f0000c0f00001
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cc00f33c3ccf033f00c8003ef00fbf033
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 5 3 2 0x3f3c3f00), c192t⟩
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tl.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 2) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 766771487
noncomputable def c193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc0f300fbc0d00c8c333007c3c000403c0003c0030f0c0d
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c193t⟩
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  decide +kernel
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 766779487
noncomputable def c194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc0f3f03403200f8c010034c3c0003c000004c0d
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c194t⟩
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  decide +kernel
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 830731207
noncomputable def c195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03200f8c0100030000004c0d
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c195t⟩
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  decide +kernel
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 8510739207
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3073013c07f01c004c0100003000007c01
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3e3cf80f330c8f323034f0d00c803e
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 21310739207
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc307cc1cc04f01fc04c01f00400100003c0c004301
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc03e30f8f3e00c8c32ff04c0d3c34f32
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 830747207
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc8f00dfc03730010000000010c004300d
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cc30f33c3cfc03ef00c8003e300f800f3
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 2) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 830755207
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc8f00dfc03730010000000010c004300d
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cc30f33c3cfc033300fbc03e300cc00f3
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 2) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 8510819207
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf3e03cc03e3cf403230fbcc13c07f0130040000c00001f004c3d
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 21310819207
noncomputable def c201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc10c04f01fc04c0100003c00007c01
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e03cc03e30f4f3d00c8c3e
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c201t⟩
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tl.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 830851427
noncomputable def c202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc3d00c803e03f00010003c0030f0c01
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c202t⟩
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  decide +kernel
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 12414731207
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c8c323ccbf0df307c0d00c8f013007c01c300000c0033000007f01
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33c0cf333cf0ff03c30ffc3c00f0ccc0f3fcf8c3ef0f8f3e00ccc0f
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 12414811207
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033cc3e33c803e0cccc3df0f40010003c003004032
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 2238723207
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e03ccc0100030000004032
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 3518771207
noncomputable def c206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f033cc3e30c803e03cfc01003700100000013004032
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c206t⟩
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  decide +kernel
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 3518851207
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc307cc1cc04f01fc04c01f00400100000c0c004301
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0f033cf3e03ccc0f3cc803e0cf403230c8c3e
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 8638723467
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc1f004f01fc04001000030000f0c01
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03ccc0f3c3cc3e30c8f3200f8f3e
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 15038731207
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03200f80f30004c010003000f000c0d
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 15038747207
noncomputable def c210tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x32300c8300d3c037f00d00004300100000f000fc0033001
noncomputable def c210tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0fff0f30c0fcf03f003cc30f3000f8c03ef00f8f0f3
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c210t⟩
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tl.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tr.values = true := by
  decide +kernel
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 2) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 15038779207
noncomputable def c211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03200f80f3300400d0003c000004c0d
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c211t⟩
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  decide +kernel
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 15038787207
noncomputable def c212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00c803e03ccc010003c000004c0d
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c212t⟩
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  decide +kernel
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 15038859207
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04c013c04cc1f303fc00003c00fc00001
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc33e03ccc3f00c833230f4f3d03f403e
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 21438723387
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3230043013c04ccc00000c00330001
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f0ccc0f333cfc3f
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 1214731247
noncomputable def c215tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28ba3e2f944a2e8c8be51292a322f94401e8f8be51292a004c9440000000040007a004c944a2e8013251007a322f944
noncomputable def c215tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3d2400098c57458002631951600098c4003c5f1a25000000088040038002611000e2646894f458002631
noncomputable def c215tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2828838041924) c215tlll c215tllr
noncomputable def c215tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3d1717c68f57490991a3d952426468f65458991a3d952400098c4f458991a3d5d1626468f4f490991a3d
noncomputable def c215tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x13227800032293820000f8a4e0a54945f1a3d951717c68f4f4945f1a3d5d2517c68f40000044382
noncomputable def c215tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599277570621) c215tlrl c215tlrr
noncomputable def c215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1600143762993) c215tll c215tlr
noncomputable def c215trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e8f8be2ba8ba322f8aea4a8c8be2ba92a004c8ae0000f8be27807a004c8aea2e801322b807a322f8ae
noncomputable def c215trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e8f8bd72a8ba322f5caa4a8c8bd72a92a004c5caa4a8f8be2b807a004c5caa2e8013172807a322f5ca
noncomputable def c215trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2798773270702) c215trll c215trlr
noncomputable def c215trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3d242645f4d74589917d395162645f4c00389917d3a4a8f8bd7280000991483000117c520cf4589917d3
noncomputable def c215trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x952517c5f4cf4945f17d35d2517c5f4d745c5f17d395242645f4c003c5f17d33d1717c5f4e545c5f17d3
noncomputable def c215trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1600153786323) c215trrl c215trrr
noncomputable def c215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2798773269962) c215trl c215trr
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52623518) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x117c44c8be2f645e01300010000), (unpackWindows 11 3 5 0x149528ba00f49524ba48f494a8b5d167a2c0038000), c215t⟩
theorem c215tlll_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tlll.values = true := by
  decide +kernel
theorem c215tllr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tllr.values = true := by
  decide +kernel
theorem c215tll_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2828838041924) c215tlll c215tllr (by decide +kernel) c215tlll_closed c215tllr_closed
theorem c215tlrl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tlrl.values = true := by
  decide +kernel
theorem c215tlrr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tlrr.values = true := by
  decide +kernel
theorem c215tlr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599277570621) c215tlrl c215tlrr (by decide +kernel) c215tlrl_closed c215tlrr_closed
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1600143762993) c215tll c215tlr (by decide +kernel) c215tll_closed c215tlr_closed
theorem c215trll_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trll.values = true := by
  decide +kernel
theorem c215trlr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trlr.values = true := by
  decide +kernel
theorem c215trl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2798773270702) c215trll c215trlr (by decide +kernel) c215trll_closed c215trlr_closed
theorem c215trrl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trrl.values = true := by
  decide +kernel
theorem c215trrr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trrr.values = true := by
  decide +kernel
theorem c215trr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1600153786323) c215trrl c215trrr (by decide +kernel) c215trrl_closed c215trrr_closed
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2798773269962) c215trl c215trr (by decide +kernel) c215trl_closed c215trr_closed
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 2) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52623518) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 1214731267
noncomputable def c216tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe0009c4716880002010000000880716880005093cf0002ad5273c000ab5400000000400f3c0004b549cf00012d5007c004eb54
noncomputable def c216tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x13aa7800000443820000eaa4e0a78b000089201e605570d4f398155c3501e602570d4f398095c359ce602570d67398155c35
noncomputable def c216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 949836837) c216tll c216tlr
noncomputable def c216trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xeaab678807992ad9e23ce64ab678a73992ad9e23e2c002ab1a78b000aac63e2c000a2e8f8b0004ac69e2c0012b1800392ad9e2
noncomputable def c216trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x273c01556db9cf00255b6c07c01556db3cf00555b6c07c00956db3ce6aab678a739aaad9e20000275520cf3c00956db
noncomputable def c216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32659659234) c216trl c216trr
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2717372123306) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x13aa055404a804e001400100010000), (unpackWindows 10 3 5 0x273c1e7801f13c58f8b4e733ce603cc0038000), c216t⟩
theorem c216tll_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tll.values = true := by
  decide +kernel
theorem c216tlr_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tlr.values = true := by
  decide +kernel
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 949836837) c216tll c216tlr (by decide +kernel) c216tll_closed c216tlr_closed
theorem c216trl_closed : every (GhostNGram.checkLocal c216M c216S 2) c216trl.values = true := by
  decide +kernel
theorem c216trr_closed : every (GhostNGram.checkLocal c216M c216S 2) c216trr.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32659659234) c216trl c216trr (by decide +kernel) c216trl_closed c216trr_closed
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 2) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2717372123306) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 1214731327
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03ccccd00c83f20004c010000c00c03000d
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 1214731347
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c83f200f8c01000300c0004ccd
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 1214731387
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0004c013c070cc000300ccc333cc
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3303cc0fe00c83f200f8c33
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 1214731447
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcd0cf3733cd0c3373001cc03730cd00004c3fc33ff0c03c00000c000303f03001
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff303fcc3ff30c3cccffe003cf30f330ff8c03e00ff80ff2000c803f2000f80ffe
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212941) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 2) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 2) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 2) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212941) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 1214731527
noncomputable def c221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30fc803e3334f010c34032300733c0004cc000000c0c0f0301
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c221t⟩
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  decide +kernel
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 1214731547
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e03cc3f2333403200f8c013c0733c000303c0004cc1
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 1214731587
noncomputable def c223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcc3fe0fc803e03ccfcd3004ccdcff0000c0f30fc0004032
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c223t⟩
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  decide +kernel
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 1214739207
noncomputable def c224tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf4900025293d1a00094a5b468002529951a00094a40038951a25000000004000000002201000e0009444003c5f1a25
noncomputable def c224tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3d1b17c68f5b490951a3d952425468f65468951a3d952400094a4f468951a3d6d1a25468f4f490951a3d
noncomputable def c224tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1875021669673) c224tlll c224tllr
noncomputable def c224tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e8a8be5168da004a945a4a8012a51654945f1a3d951b17c68f4f4945f1a3d6d2517c68f407a004a945
noncomputable def c224tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x12a2780002a293820000f8a4e0a92a3e2f945a4a8a8be51407a3e2f945a368f8be5140000044382
noncomputable def c224tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2807342233925) c224tlrl c224tlrr
noncomputable def c224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1874423913021) c224tll c224tlr
noncomputable def c224trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e8f8be2da8da2a2f8b6a4a8a8be2da92a004a8b60000f8be27807a004a8b6a368012a2d807a2a2f8b6
noncomputable def c224trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e8f8bdb2a8da2a2f6caa4a8a8bdb2a92a004a6caa4a8f8be2d807a004a6caa3680129b2807a2a2f6ca
noncomputable def c224trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2807363205302) c224trll c224trlr
noncomputable def c224trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3d242545f4db4689517d3951a2545f4c00389517d3a4a8f8bdb280000951483000117c520cf4689517d3
noncomputable def c224trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x952517c5f4cf4945f17d36d2517c5f4db46c5f17d395242545f4c003c5f17d33d1b17c5f4e546c5f17d3
noncomputable def c224trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1875031431123) c224trrl c224trrr
noncomputable def c224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2807363204810) c224trl c224trr
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44234910) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x117c44a8be2f545e01280010000), (unpackWindows 11 3 5 0x149528da00f49524da48f494a8d6d1a7a340038000), c224t⟩
theorem c224tlll_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tlll.values = true := by
  decide +kernel
theorem c224tllr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tllr.values = true := by
  decide +kernel
theorem c224tll_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1875021669673) c224tlll c224tllr (by decide +kernel) c224tlll_closed c224tllr_closed
theorem c224tlrl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tlrl.values = true := by
  decide +kernel
theorem c224tlrr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tlrr.values = true := by
  decide +kernel
theorem c224tlr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2807342233925) c224tlrl c224tlrr (by decide +kernel) c224tlrl_closed c224tlrr_closed
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1874423913021) c224tll c224tlr (by decide +kernel) c224tll_closed c224tlr_closed
theorem c224trll_closed : every (GhostNGram.checkLocal c224M c224S 2) c224trll.values = true := by
  decide +kernel
theorem c224trlr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224trlr.values = true := by
  decide +kernel
theorem c224trl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2807363205302) c224trll c224trlr (by decide +kernel) c224trll_closed c224trlr_closed
theorem c224trrl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224trrl.values = true := by
  decide +kernel
theorem c224trrr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224trrr.values = true := by
  decide +kernel
theorem c224trr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1875031431123) c224trrl c224trrr (by decide +kernel) c224trrl_closed c224trrr_closed
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2807363204810) c224trl c224trr (by decide +kernel) c224trl_closed c224trr_closed
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 2) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44234910) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 1214747207
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcf3fec3f83fe03cc03e00c83f233340000004c013f3703e
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 8894755207
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0034c0df0340010000c00f000c01
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00cf03303cc3f203c8cf2f3c803e
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 15294755207
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x32303c8f00dfc03430cd0c004c00d00003300000007300d
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fcc033f00cc00f300fc8003ecc3c8f0f2fc3cb0033
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 2) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 21694755207
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c0fc0320fc803e300430d0000cc00004ccd
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 1214811287
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf300fb033f3c803233c83f2f0f4c0130f7c0c0003c000004cfd
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 1214811327
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03cccfd00c83f2f030001000000c3030c01
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 1214811527
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3f3c00003c0f0f0cfc
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c83f200f8cfd30043013c04ffd
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 1214851427
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f3c3c0003c0030f00fc
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3f200f8cfd3004c3df0f4032
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part030
