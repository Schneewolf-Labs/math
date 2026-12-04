import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part112
noncomputable def c175M : Machine 4 := unpackMachine4 16847361377
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303200cc800c100f0400320033003cc000c000f0033c00fcc
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc0cce0000c003f0ffc8000e0c3c83cf20cfc800ce
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 2) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 16847361397
noncomputable def c176tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x304c3f00033300cc303c003f0000c000f0c03c303f0
noncomputable def c176tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x32c3f04cfc10ff0433c100f0703c130f040fc1
noncomputable def c176tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c176tll c176tlr
noncomputable def c176trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f3b00ce3033803ce00038300e0c0c800f2c03c800ce
noncomputable def c176trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ff000ff003f003ff03030000cc00300c0cc303
noncomputable def c176tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c176trl c176trr
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c176t⟩
theorem c176tll_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tll.values = true := by
  decide +kernel
theorem c176tlr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tlr.values = true := by
  decide +kernel
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c176tll c176tlr (by decide +kernel) c176tll_closed c176tlr_closed
theorem c176trl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176trl.values = true := by
  decide +kernel
theorem c176trr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176trr.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c176trl c176trr (by decide +kernel) c176trl_closed c176trr_closed
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 2) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 16847361477
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f040fc00c00f0c3c30fc
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc338003c00cc0e00c8c3200380ce
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 16847361497
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fc0cef0c800e000c03203043c133f003003c00fcf3f0c32
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 16847361537
noncomputable def c179tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fcc0fc0c3f0003f0c0f0000c000f0c03c003f0
noncomputable def c179tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f040fc1c3f04c3c1c030403c1c0f0433c1
noncomputable def c179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c179tll c179tlr
noncomputable def c179trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033800cec0338000e000cb00320c0c8300e
noncomputable def c179trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03ff003f003fcc003c0f38c3ce0000c003f
noncomputable def c179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c179trl c179trr
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c179t⟩
theorem c179tll_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tll.values = true := by
  decide +kernel
theorem c179tlr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tlr.values = true := by
  decide +kernel
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c179tll c179tlr (by decide +kernel) c179tll_closed c179tlr_closed
theorem c179trl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trl.values = true := by
  decide +kernel
theorem c179trr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trr.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c179trl c179trr (by decide +kernel) c179trl_closed c179trr_closed
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 2) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 16847361557
noncomputable def c180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fcc3200380ce03043c100c00f003f0032
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c180t⟩
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  decide +kernel
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 16847361577
noncomputable def c181tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4157ddf7315365f77dcc64d87ddf7301051f77dcc54d87ddf7300455f77dcc64d8001f7309450007dcc54d8001f7300450007ca0000000006000005f7779000017dddf000451f77dcc
noncomputable def c181tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x22a603eeeca0a980fbbb20009bbeeea8002000050e012803eeea80086efbbaaa2a60000e0800200f9a2922900000e080006eef20100087dddf4000000032010001bbbe0466c98000382
noncomputable def c181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1732582538700) c181tll c181tlr
noncomputable def c181trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x82a67ddd9ba6c99f7766e9b26001d9b88a9800766e82a6001d9b88a99f7766e00217ddd4f80081f7753e00097ddd4fa6c9eefbbb222a7bbeeeca0a9eefbbb200087ddd4f804a0007566
noncomputable def c181trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x54d9bbee77d9366efb9df0115bbee77d53600fb9df64d803ee77c1056efb9df011403ee77d536000099f64d8000267c045000040382a77ddd9ba6c9df7766e2514000267c10500fb9df
noncomputable def c181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 595355727470) c181trl c181trr
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2665430891442) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x377d80fbbeee7ddc0038000), (unpackWindows 12 3 5 0x129364e0a991530020c9b1536128a041402280020000), c181t⟩
theorem c181tll_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tll.values = true := by
  decide +kernel
theorem c181tlr_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tlr.values = true := by
  decide +kernel
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1732582538700) c181tll c181tlr (by decide +kernel) c181tll_closed c181tlr_closed
theorem c181trl_closed : every (GhostNGram.checkLocal c181M c181S 2) c181trl.values = true := by
  decide +kernel
theorem c181trr_closed : every (GhostNGram.checkLocal c181M c181S 2) c181trr.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 595355727470) c181trl c181trr (by decide +kernel) c181trl_closed c181trr_closed
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 2) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2665430891442) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 16847361597
noncomputable def c182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c03f00380ce000c3c100c80fc00c00f00304c32
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c182t⟩
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  decide +kernel
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 18127409217
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf340cc100f0430f0000c00f30003c000c1
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc300300f0c00ce300c8000e03c380003
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 2) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 18127425217
noncomputable def c184tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c30cf0333c030f0000c000f0c03c00cf0
noncomputable def c184tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc803cdc0f34c3c1c030403c1c0f0433c1
noncomputable def c184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c184tll c184tlr
noncomputable def c184trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333b00ce30338000e03ccb0f3233cc800ce
noncomputable def c184trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cff003f03cfc33c33333800030c00c003f
noncomputable def c184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199886) c184trl c184trr
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c184t⟩
theorem c184tll_closed : every (GhostNGram.checkLocal c184M c184S 2) c184tll.values = true := by
  decide +kernel
theorem c184tlr_closed : every (GhostNGram.checkLocal c184M c184S 2) c184tlr.values = true := by
  decide +kernel
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 2) c184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c184tll c184tlr (by decide +kernel) c184tll_closed c184tlr_closed
theorem c184trl_closed : every (GhostNGram.checkLocal c184M c184S 2) c184trl.values = true := by
  decide +kernel
theorem c184trr_closed : every (GhostNGram.checkLocal c184M c184S 2) c184trr.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 2) c184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199886) c184trl c184trr (by decide +kernel) c184trl_closed c184trr_closed
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 2) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 18127505217
noncomputable def c185tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32010001dcbc8066da8007da00001bee5f000026fb97d822aa001f6820aa8007da0000000006000006fb97900114001f682caa8007da0
noncomputable def c185tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x800014388a4000038255500000e09b540000382259403efb56b3680fbed5000803eeca404500fbed5041403efb57d3680fbed5
noncomputable def c185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 124975121) c185tll c185tlr
noncomputable def c185trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9b6a000100c04b000756e0114000100ecaa80004039fa67df7cd80026fb953e00207df72a804b1f7dcaa55667df7cd80086fb953e
noncomputable def c185trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf4fc03ee7dc8aa80fb9f782aa03ee7deb3f00fb9f704147df6b9d55980076efacda0002a7fd368000a9f01147df6b9e7e980076ef
noncomputable def c185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 645587274399) c185trl c185trr
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 569892010) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1f7d01f7bee40038000), (unpackWindows 17 3 5 0x7a7eacfc025a6dad95582aa45567e9aab30021e9b6b3692ca041402280020000), c185t⟩
theorem c185tll_closed : every (GhostNGram.checkLocal c185M c185S 2) c185tll.values = true := by
  decide +kernel
theorem c185tlr_closed : every (GhostNGram.checkLocal c185M c185S 2) c185tlr.values = true := by
  decide +kernel
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 2) c185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 124975121) c185tll c185tlr (by decide +kernel) c185tll_closed c185tlr_closed
theorem c185trl_closed : every (GhostNGram.checkLocal c185M c185S 2) c185trl.values = true := by
  decide +kernel
theorem c185trr_closed : every (GhostNGram.checkLocal c185M c185S 2) c185trr.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 2) c185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 645587274399) c185trl c185trr (by decide +kernel) c185trl_closed c185trr_closed
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 2) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 569892010) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 20942593217
noncomputable def c186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f00c800e03380c10f040f000c0c3000040cd
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c186t⟩
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  decide +kernel
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 462609237
noncomputable def c187tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x4c3300c0300330000c0c0300c0c30330
noncomputable def c187tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330700c10c304c301300040301c0c0400c1
noncomputable def c187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196609) c187tll c187tlr
noncomputable def c187trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03cb0032003cb00cd333043cc1003340032
noncomputable def c187trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc030f00030030cc30e30038030ec0c380003
noncomputable def c187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c187trl c187trr
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199873) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c187t⟩
theorem c187tll_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tll.values = true := by
  decide +kernel
theorem c187tlr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tlr.values = true := by
  decide +kernel
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196609) c187tll c187tlr (by decide +kernel) c187tll_closed c187tlr_closed
theorem c187trl_closed : every (GhostNGram.checkLocal c187M c187S 2) c187trl.values = true := by
  decide +kernel
theorem c187trr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187trr.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c187trl c187trr (by decide +kernel) c187trl_closed c187trr_closed
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 2) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199873) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 462609257
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc10030700c1c0c04c00100c04c30100004c3300c0300330000c03030c0cc30001
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300c30000c00c3c0c38000e00c38c30e003c80032c00c800cd333043cc1c033700f2
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199873) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 2) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199873) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 462609277
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3040cc100004330cccc3003010c0303330cccc33030000c0303000cc3300c
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c0cc300c38ccf2000380003303c8c032003c8cccd303340ccd000c80cf2
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 2) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 462609297
noncomputable def c190tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ccccc0300ccc0300330000c03030cc0c03330
noncomputable def c190tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33073301003040301000043001cc0043301
noncomputable def c190tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c190tll c190tlr
noncomputable def c190trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c800f2303c80032303340ccd33334c032
noncomputable def c190trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3330cc0c30330cc00300038030e0000c00c3
noncomputable def c190tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c190trl c190trr
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c190t⟩
theorem c190tll_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tll.values = true := by
  decide +kernel
theorem c190tlr_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tlr.values = true := by
  decide +kernel
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c190tll c190tlr (by decide +kernel) c190tll_closed c190tlr_closed
theorem c190trl_closed : every (GhostNGram.checkLocal c190M c190S 2) c190trl.values = true := by
  decide +kernel
theorem c190trr_closed : every (GhostNGram.checkLocal c190M c190S 2) c190trr.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c190trl c190trr (by decide +kernel) c190trl_closed c190trr_closed
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 2) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 462609337
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcc0004f0c303030c3330cf03fc033000c0c303cc000c
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30f0c003003830e0c0c33203c83cd03040cd00c83f2
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 462609357
noncomputable def c192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3010304fcc3c30ccc0004cf03fc033000c0c303cc0c0c
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30f0c003003830e0c0c33203c83cd0c340cd00c83f2
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c192t⟩
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tl.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 462609377
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x43013c30ccc3f30cf03fc033000c0c303cc0c0c
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c30c380030c0c0f20fc803203343cd0cc800e
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 462609437
noncomputable def c194tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0fcc0cf0f3c033000c0c30f0c0f30
noncomputable def c194tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc33f3cfc3ff0f3c30f3c3c0cf3f3c
noncomputable def c194tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c194tll c194tlr
noncomputable def c194trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320f34fcdff34ccd0c040c10337ccd
noncomputable def c194trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c303030c30e03c83f20038003
noncomputable def c194tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c194trl c194trr
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c194t⟩
theorem c194tll_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tll.values = true := by
  decide +kernel
theorem c194tlr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tlr.values = true := by
  decide +kernel
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c194tll c194tlr (by decide +kernel) c194tll_closed c194tlr_closed
theorem c194trl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194trl.values = true := by
  decide +kernel
theorem c194trr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194trr.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c194trl c194trr (by decide +kernel) c194trl_closed c194trr_closed
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 462609457
noncomputable def c195tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf0000100cf0f3300c0f3033cf0cc3033030cc33030000c0303000cc03330
noncomputable def c195tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3304ccc13c30700c10c3040cc1f0c07030130c04f00130007c00100c0400c1
noncomputable def c195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196609) c195tll c195tlr
noncomputable def c195trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cb00f2c00c83ccd000cbc03203334c0cdf033400cd0f304fcc1c03370ccd
noncomputable def c195trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330f0cc30030c0003c000f00c330c38030ec0c38c00ec33c8000ef003bc30e
noncomputable def c195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c195trl c195trr
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249025) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3c3f0cc00), c195t⟩
theorem c195tll_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tll.values = true := by
  decide +kernel
theorem c195tlr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tlr.values = true := by
  decide +kernel
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196609) c195tll c195tlr (by decide +kernel) c195tll_closed c195tlr_closed
theorem c195trl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trl.values = true := by
  decide +kernel
theorem c195trr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trr.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c195trl c195trr (by decide +kernel) c195trl_closed c195trr_closed
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 2) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249025) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 462609477
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc10330400013ccf3f33c00c04303cfc0f3f030000c0303000cc0333c
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c3fc3c8000e00c3bf032003c800323c337f0cd3c0c8f0f2
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 2) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 462609497
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x340301003040cc1000f0303c000c0303000cc00001
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30000c30033c00c000e003340032003c8030e
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 2) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 462609557
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x43013cf0cfc3ff0cf03fc033000c0c303cc0c3c
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c30c380030c0c0f20fc803203343cd0cc800e
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 462617237
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304301cc04f01303000100c303030c3001
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c800ec03803233040cdc3340f2
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 462617257
noncomputable def c200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04301cc0400100c0c303033001
noncomputable def c200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f20038032c3040cdc3340f2
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c200t⟩
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tl.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tr.values = true := by
  decide +kernel
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 462617277
noncomputable def c201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10c073013c0400100c0c303033001
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f2003b03203370cd00c80f2
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c201t⟩
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tl.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 462617297
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304301cc04f01000700100c0c303030c01
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003c3c800e000f03203370cd00c80f2
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 462617337
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x38003033403203c80010c0400c00c0c3030300c1
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 462617457
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc04301cc04f01000700100c0c3030f3c01
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303cb0f20038032c3040cdc337032
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 462617477
noncomputable def c205tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x90ad9d69b8aaea01da6e090a80769b8aaeb675a6e2aba800058c00000000602ab380001802636000060090a800058c
noncomputable def c205tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc806abada765cc242b69d9732abad9d65cc242b69da6e2aba80765cc242a01d973090ad9d65cc
noncomputable def c205tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936376093112) c205tlll c205tllr
noncomputable def c205tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x259d6841aaeb69d9cb490ada7672d000800230c6abad9d672d8556000ec76aba807672d242a01d9cb490ad9d672d
noncomputable def c205tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x85573b3ad540483aceb555d573b3ad55755baceb555d563b3ad561558eceb5501203b3ad56155baceb55
noncomputable def c205tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 631728193) c205tlrl c205tlrr
noncomputable def c205tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603499211549) c205tll c205tlr
noncomputable def c205trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x484ed3b550120eb4ed55755ced3b5585573b4ed55755bad3b555d563b4ed561558ed3b5501203b4ed56155bad3b55
noncomputable def c205trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x120000eb697558003ada8556000eb68002000060e0130000edb5755800038285560000e0804c0000da2
noncomputable def c205trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 537356385) c205trll c205trlr
noncomputable def c205trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17558ed3ada5d573b3ab6a155ceceada01213b3ab6a155baceada85563b3ab680480eceada5d56eb3ab680483aceada
noncomputable def c205trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x118000100e155ced3ada01213b4eb680483ad3ada01203b4eb69755bad3ada8556eb4eb69755ced3ada
noncomputable def c205trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2290709510874) c205trrl c205trrr
noncomputable def c205tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603514723034) c205trl c205trr
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19409988437) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x169daceb00769da6eb4c769cece759c3b380018000), (unpackWindows 8 3 5 0x1304856aba80908556baac0020000), c205t⟩
theorem c205tlll_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tlll.values = true := by
  decide +kernel
theorem c205tllr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tllr.values = true := by
  decide +kernel
theorem c205tll_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936376093112) c205tlll c205tllr (by decide +kernel) c205tlll_closed c205tllr_closed
theorem c205tlrl_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tlrl.values = true := by
  decide +kernel
theorem c205tlrr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tlrr.values = true := by
  decide +kernel
theorem c205tlr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 631728193) c205tlrl c205tlrr (by decide +kernel) c205tlrl_closed c205tlrr_closed
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603499211549) c205tll c205tlr (by decide +kernel) c205tll_closed c205tlr_closed
theorem c205trll_closed : every (GhostNGram.checkLocal c205M c205S 2) c205trll.values = true := by
  decide +kernel
theorem c205trlr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205trlr.values = true := by
  decide +kernel
theorem c205trl_closed : every (GhostNGram.checkLocal c205M c205S 2) c205trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 537356385) c205trll c205trlr (by decide +kernel) c205trll_closed c205trlr_closed
theorem c205trrl_closed : every (GhostNGram.checkLocal c205M c205S 2) c205trrl.values = true := by
  decide +kernel
theorem c205trrr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205trrr.values = true := by
  decide +kernel
theorem c205trr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2290709510874) c205trrl c205trrr (by decide +kernel) c205trrl_closed c205trrr_closed
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603514723034) c205trl c205trr (by decide +kernel) c205trl_closed c205trr_closed
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 2) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19409988437) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 462617497
noncomputable def c206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0303c80cd00c800e00343010304c3c00c0c300004c0d
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c206t⟩
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  decide +kernel
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 462633217
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd000040c010030433f0000c030300c3c03ff0
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c000300c0c0f3203f34003200cc8000e
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 1 3 2 0x0), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 2) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 3022689217
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03043c100f43f000c0c3003c0001
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3ce00c800e0338003
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 4302689217
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf0f3800e033800303f40c10f043f000c0c300004032
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 5582689217
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf0f3800e033800303f40c10f043f000c0c300004032
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 10702689217
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00040c10f043f000c0c3033c0ff0
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf000c00f033c0ce00c833200383ce
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 11982689217
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfd00ff400c1000040c0103f0433f003fc030f0000c0303000fc03ff0
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf00c0c0f030033c03ce03f380f32000c80332000380003
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 1 3 2 0x0), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 2) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 17102689217
noncomputable def c213tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x621e01c5741e8780715d0621f99e6681e87e6799a0000801c5741887c5799a07a1f15e6681f4b80001800000000060094b8000180001915e668000666799a0
noncomputable def c213tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3113ccf2f50f44f33cbd43d038af2f40c42f33cbd43d0bccf2f40002f3363100013ccd8c58878006a21000038ad8440020006a217a1e001a8840c40e2bcbd
noncomputable def c213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c213tll c213tlr
noncomputable def c213trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x621f15e5139e87c57944e621e01c50b9e87807142e001915e513804a0000b9a43e80002e69887800040e43e8000e374002000040e7a1e0001038006007142e
noncomputable def c213trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3113ccdf9d0f44f337e743d038adf9c0c42f337e743d0bccdf9c0c400037c743d0000df1c0440000303621f99e5139e87e67944e43d00000c0c0c40e2b7e7
noncomputable def c213tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1718064206) c213trl c213trr
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19864238301) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xccf315e6799af3300e238ac0018000), (unpackWindows 9 3 5 0x21f40128f43d887800c43d006200020000), c213t⟩
theorem c213tll_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tll.values = true := by
  decide +kernel
theorem c213tlr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tlr.values = true := by
  decide +kernel
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c213tll c213tlr (by decide +kernel) c213tll_closed c213tlr_closed
theorem c213trl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213trl.values = true := by
  decide +kernel
theorem c213trr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213trr.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1718064206) c213trl c213trr (by decide +kernel) c213trl_closed c213trr_closed
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 2) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19864238301) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 20942689217
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fc3ce00380ce000c0fd03043c10fc003030c00f00004032
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 22222689217
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0f3800e033800303f40c10f043f000c0c300004032
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 1742697217
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03200380ce03043c100c0c3000040fd
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 3022697217
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03200380ce03043c100c0c3000040fd
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 4302697217
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03200380ce03043c100c0c3000040fd
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 5582697217
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03200380ce03043c100c0c3000040fd
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 8142697217
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03200380ce03043c100c0c3000040fd
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 9422697217
noncomputable def c221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03200380ce03043c100c0c3000040fd
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c221t⟩
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  decide +kernel
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 10702697217
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03200380ce03043c100c0c3000040fd
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 11982697217
noncomputable def c223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03200380ce03043c100c0c3000040fd
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c223t⟩
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  decide +kernel
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 14542697217
noncomputable def c224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fc03200380ce03043c100c0c3000040fd
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c224t⟩
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  decide +kernel
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 15822697217
noncomputable def c225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0700100c0c300004c01
noncomputable def c225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033b0ce000f03203f70fd00c800e
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c225t⟩
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  decide +kernel
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 17102697217
noncomputable def c226tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304c01030400100c0c30f0c3001
noncomputable def c226tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc83fdcff70fdcf04fc103f4cfd
noncomputable def c226tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c226tll c226tlr
noncomputable def c226trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf38cce0f380ce30c800e303b0ce
noncomputable def c226trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f000f00300fc0ff
noncomputable def c226tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c226trl c226trr
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c226t⟩
theorem c226tll_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tll.values = true := by
  decide +kernel
theorem c226tlr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tlr.values = true := by
  decide +kernel
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c226tll c226tlr (by decide +kernel) c226tll_closed c226tlr_closed
theorem c226trl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226trl.values = true := by
  decide +kernel
theorem c226trr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226trr.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c226trl c226trr (by decide +kernel) c226trl_closed c226trr_closed
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 18382697217
noncomputable def c227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0300fc0ce00c800e000c3c100f400100c0c3003040fd
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c227t⟩
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  decide +kernel
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 20942697217
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f00c800e03380c10f040f000c0c3000040fd
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 22222697217
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fc03200380ce03043c100c0c3000040fd
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 462705237
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c100070010304ccc00c0c30c033ccc
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff2003b3f2c3f40320fc8ff2
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 462705257
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f700103070c13333ccc00c0c30f030001
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff2ffc800ef3c83f2c3f403233cb3f2
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 462705277
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc0040c1c307ccc00c0c303330001
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00ec038ff200c83f2cfcbff2
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 462705337
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x10c04ccc0c30f0c3f30ff00030f3000c0c3033c0c0c
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c30c380030c0c0f20fc803203f43fd0cc800e
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 462705477
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c103f4c01f0040c1f3f000100c0c3033f3001
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c00ef038003cfc8ff200cb0320fcbff2
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 462713237
noncomputable def c235tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc0400c133c040f01c3c043f010000430cccc3303030000c30030300330001
noncomputable def c235tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303c330f0c00030003b000e00f0c03f2c0fcb00fd3030400fd000c8c3f2
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c235t⟩
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tl.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tr.values = true := by
  decide +kernel
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 2) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 462713257
noncomputable def c236tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300040301000043ccccf33300010c330330cccc30300c000c03030cc03330cc
noncomputable def c236tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300f4033d3030400c1c0304ccc10fc070f0133c07330130c04330103c073f01
noncomputable def c236tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197377) c236tll c236tlr
noncomputable def c236trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fc8c3f2333c80cf2c33c803f2c03cb0032003cb00fd30cf400fd000c8c0f2
noncomputable def c236trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f0cc3c3cf30cccc30f30c03c30330c30c3cc30c0003c003b030e0030f0cc3
noncomputable def c236tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c236trl c236trr
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197437) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 5 3 2 0x330ccc00), c236t⟩
theorem c236tll_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tll.values = true := by
  decide +kernel
theorem c236tlr_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tlr.values = true := by
  decide +kernel
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197377) c236tll c236tlr (by decide +kernel) c236tll_closed c236tlr_closed
theorem c236trl_closed : every (GhostNGram.checkLocal c236M c236S 2) c236trl.values = true := by
  decide +kernel
theorem c236trr_closed : every (GhostNGram.checkLocal c236M c236S 2) c236trr.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c236trl c236trr (by decide +kernel) c236trl_closed c236trr_closed
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 2) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197437) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 462713277
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30700c10fc070f0133c073f01300040001c000430cc000c03030cc3300f01
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303c330f0f000330038000300f0f03f230fcb0032c03f4003200fc8000e
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 2) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 462713337
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x10c04ccc0c30f0c3f30ff00030f3000c0c3033c0c0c
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c30c380030c0c0f20fc803203f43fd0cc800e
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 1743169217
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c00f00380ce000c3c100f400100c00f00304032
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 3023169217
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c00f00380ce000c3c100f400100c00f00304032
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 4303169217
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c00f00380ce000c3c100f400100c00f00304032
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 5583169217
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c00f00380ce000c3c100f400100c00f00304032
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 8143169217
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c00f00380ce000c3c100f400100c00f00304032
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 18383169217
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c03f00380ce000c3c100f400100c00f00304032
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 20943169217
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c03f00380ce000c3c100f400100c00f00304032
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 1743193217
noncomputable def c246tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc04001c004301ccc00f000c30300cc30f0
noncomputable def c246tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf403dc0f433d0f073c103070c13304fc1
noncomputable def c246tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c246tll c246tlr
noncomputable def c246trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30e033b0ce003b00e0cc80f2c3c830e
noncomputable def c246trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f003cc0f0c3f0c30c0cf03030ccc3
noncomputable def c246tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c246trl c246trr
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c246t⟩
theorem c246tll_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tll.values = true := by
  decide +kernel
theorem c246tlr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tlr.values = true := by
  decide +kernel
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c246tll c246tlr (by decide +kernel) c246tll_closed c246tlr_closed
theorem c246trl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246trl.values = true := by
  decide +kernel
theorem c246trr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246trr.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c246trl c246trr (by decide +kernel) c246trl_closed c246trr_closed
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 1743361217
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033800303043c100c00f00004032
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 3023361217
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033800303043c100c00f00004032
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 14543377217
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc00e033403203380c10f040f000c0c30000400d
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 14543385217
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f00c800e03380c10f040f000c0c3000040cd
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 14543393217
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f00c800e03380c10f040f000c0c3000040cd
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 14543425217
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0400cd0ffc00001003040cf00f3c000f0000c030300c3c033f0
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc0cce0000c003f03cc8000e03f34003200cc800ce
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 2) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 14543433217
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c1003340c010ffc00001003040cf00f3c000f0000c030300c3c033f0
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cfc0f030000c0303000fc000e00338033203f34003203cc80cce
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 2) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 14543457217
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7c0103043c133c3cf000c0c3003c0001
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300ff03200380ce3ff7ffd33f7cfd0ff4032
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 14543465217
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f040fd0f040c1c3073c1c004cf000040f000c0c30c3c0c01
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fc003c338ccec00c00e30380320ff73fdc0c80ce
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 14543473217
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c10f040f000c0c30f0c0001
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fc0cef3f40320038003
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 14543497217
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f00c800e03380c10f040f000c0c3000040fd
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 15823425217
noncomputable def c258tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x1c33c0ccf00f3c030f0000c000f0c03c00cf0
noncomputable def c258tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf34c3c10cf0403c10c00400c1c030703c1
noncomputable def c258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196609) c258tll c258tlr
noncomputable def c258trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0338000e0033b0f32000c8c03203cc8cf32
noncomputable def c258trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cff003f03cfc00030333b0cce33338003f
noncomputable def c258tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c258trl c258trr
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c258t⟩
theorem c258tll_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tll.values = true := by
  decide +kernel
theorem c258tlr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tlr.values = true := by
  decide +kernel
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196609) c258tll c258tlr (by decide +kernel) c258tll_closed c258tlr_closed
theorem c258trl_closed : every (GhostNGram.checkLocal c258M c258S 2) c258trl.values = true := by
  decide +kernel
theorem c258trr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258trr.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c258trl c258trr (by decide +kernel) c258trl_closed c258trr_closed
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 2) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 15823465217
noncomputable def c259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf04c0103070c133c000100c00f0c3c3001
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ff0ce3338003c0c800e0ff73fd00c80ce
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c259t⟩
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 15823505217
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd0ff40c10f04c3d0fc000100c00f033c0c01
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc00300fc0ff00380ce00cb0320fc83ce
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 17103361237
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc00e00c8c320338001030400c00c00f003303c1
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 17103361277
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f30c800e03380c10f040cc00c00f00004032
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 17103361297
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f30c800e03380c10f040cc00c00f00004032
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 17103361377
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c803320030403c1000c803cc03f300cf0000c000f0003300001
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc0cce0000c003f0ffc8000e0c3c83cf20cfc800ce
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 2) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 17103361397
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303200cc803c10300400c1000c803cc03f300cf0000c000f0003300001
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cfc0f030000c0303000fc000e0033833f20c3c83cf20ffc80cce
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 2) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 17103361497
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040010304cfc00c00f003f3cfc
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fc0ce30cbc320038003
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 17103361557
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f30c800e03380c10f040fc00c00f00004032
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 17103361577
noncomputable def c268tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x455f77dcc54d97ddf7300451f77dcc54d87ddf7319361f77dcc0414001f7315360007dcc000000006000005f7779000007dddf019360007dcc
noncomputable def c268tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x800fbbaa0009bbeeeaa6c980003820008000143804a0000ca200000cbe0440020008a2900080065f4000000032010001bbbc8060a98000382
noncomputable def c268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1732582538700) c268tll c268tlr
noncomputable def c268trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26c99f7766e22a77ddd9b88a9800766e9b26001d9b88a99f7766e00087ddd4f80025f7753e9b2603eeec88a9eefbbb29b27bbeeec8008001953e
noncomputable def c268trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x414000279c0456efb9df54d9bbee77d9366efb9df011403ee77d53600fb9df0114000100d536000099f64d8000267d93600fb9df
noncomputable def c268tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2665529964142) c268trl c268trr
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 595256654770) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1bbec07d8019beee7ddc0038000), (unpackWindows 9 3 5 0x4d9322a600419362a6c041402280020000), c268t⟩
theorem c268tll_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tll.values = true := by
  decide +kernel
theorem c268tlr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tlr.values = true := by
  decide +kernel
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1732582538700) c268tll c268tlr (by decide +kernel) c268tll_closed c268tlr_closed
theorem c268trl_closed : every (GhostNGram.checkLocal c268M c268S 2) c268trl.values = true := by
  decide +kernel
theorem c268trr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268trr.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2665529964142) c268trl c268trr (by decide +kernel) c268trl_closed c268trr_closed
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 2) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 595256654770) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 18383369217
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c03f00380ce000c3c1003400100c00f00304032
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 18383409217
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c03f00380ce000c3c1003400100c00f00304032
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 18383425217
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c03f00380ce000c3c1003400100c00f00304032
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 18383489217
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c03f00380ce000c3c100f400100c00f00304032
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 18383505217
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc80fc1000f4303d0000400c1000c000f000fc003c1
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3c00c003f0c0fc00030003800ce00f383003
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 2) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 526609217
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334ff00304f3000c0c300cc0cf0
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c303030c30e00c83320038003
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 526617237
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cc04f010304c0c00c303030c0301
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c800ec03b03203370cd00c80f2
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 526617257
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3073013c0700100c0c303030301
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f2003b03203370cd00c80f2
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 526617277
noncomputable def c277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f2003b032c33403203cb0c13c040c10c0403030c0c0ccc040cd
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c277t⟩
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  decide +kernel
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 526617337
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000c0cd00c80f2303030100c0c3000300c1
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 526617457
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1cc04f01fc07c0100c0c3030f0301
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f2003b03203370cd00c80f2
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 526617477
noncomputable def c280tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2abada769b8042a01da6e2abad9d69b8042b675a6e004c8000da000000000602ab38000180aaea0001632aba80769b8
noncomputable def c280tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc80410ada765cc042a00017b010ad9d65ccaaea01d973010a80765ccaaeb6759732abada765cc
noncomputable def c280tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71632906680) c280tlll c280tllr
noncomputable def c280tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x59d6841042b6759cb6abada7672d042b69d9cb410a807672d5d56000ec761558003b1daaea01d9cb6abad9d672d
noncomputable def c280tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x85573b3ad540083aceb555d573b3ad55755baceb555d563b3ad561558eceb5500203b3ad56155baceb55
noncomputable def c280tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94857281) c280tlrl c280tlrr
noncomputable def c280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3631121) c280tll c280tlr
noncomputable def c280trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x84ed3b550020eb4ed55755ced3b5585573b4ed55755bad3b555d563b4ed561558ed3b5500203b4ed56155bad3b55
noncomputable def c280trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x85563b3ab6a1558003ada5d563b3ab680020008cb25d560000e0a1558000382000800018397558003ada
noncomputable def c280trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536984421) c280trll c280trlr
noncomputable def c280trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x85563b4eb680084eceada5d563b4eb69755ceceada5d56eb3ab6a155baceada0020eb3ab6a155ceceada
noncomputable def c280trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x118000100c0084ed3ada0020006eb69755ced3ada5d56eb4eb6a155bad3ada0020eb4eb6a155ced3ada
noncomputable def c280trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2163030746) c280trrl c280trrr
noncomputable def c280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2163010266) c280trl c280trr
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2230119253) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x3769daceb00769da6eb4c769cece759c3b380018000), (unpackWindows 7 3 5 0x856aba80108556baac0020000), c280t⟩
theorem c280tlll_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tlll.values = true := by
  decide +kernel
theorem c280tllr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tllr.values = true := by
  decide +kernel
theorem c280tll_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71632906680) c280tlll c280tllr (by decide +kernel) c280tlll_closed c280tllr_closed
theorem c280tlrl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tlrl.values = true := by
  decide +kernel
theorem c280tlrr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tlrr.values = true := by
  decide +kernel
theorem c280tlr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94857281) c280tlrl c280tlrr (by decide +kernel) c280tlrl_closed c280tlrr_closed
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3631121) c280tll c280tlr (by decide +kernel) c280tll_closed c280tlr_closed
theorem c280trll_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trll.values = true := by
  decide +kernel
theorem c280trlr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trlr.values = true := by
  decide +kernel
theorem c280trl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536984421) c280trll c280trlr (by decide +kernel) c280trll_closed c280trlr_closed
theorem c280trrl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trrl.values = true := by
  decide +kernel
theorem c280trrr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trrr.values = true := by
  decide +kernel
theorem c280trr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2163030746) c280trrl c280trrr (by decide +kernel) c280trrl_closed c280trrr_closed
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2163010266) c280trl c280trr (by decide +kernel) c280trl_closed c280trr_closed
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 2) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2230119253) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 3086689217
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03043c100f43f000c0c3003c0001
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3ce00c800e0338003
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 4366689217
noncomputable def c282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf000c0ce0f3800f00c83c103f43f000c0c30030400e
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c282t⟩
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  decide +kernel
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 1806697217
noncomputable def c283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e03380030f040fd00c0c300304032
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c283t⟩
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  decide +kernel
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 3086697217
noncomputable def c284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03200380ce03043c100c0c3000040fd
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c284t⟩
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  decide +kernel
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 4366697217
noncomputable def c285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e03380030f040fd00c0c300304032
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c285t⟩
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  decide +kernel
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 9486697217
noncomputable def c286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03200380ce03043c100c0c3000040fd
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c286t⟩
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  decide +kernel
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 14606697217
noncomputable def c287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380030f040fd00c0c300304032
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c287t⟩
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  decide +kernel
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 15886697217
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c3030070c1
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ce000c00ec3f4032c0c80ce
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part112
