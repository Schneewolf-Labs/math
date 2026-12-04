import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part123
noncomputable def c308M : Machine 4 := unpackMachine4 187409497
noncomputable def c308tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x55d29f4195400054a7d074d1575500369d3400000a7d065515748003693100000000000c0081070000030000000a7d00c00001500001d34
noncomputable def c308tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x75574028a7d61575900a29f5801574028a7d61d54f00a29f5801574000a7d61d55d00029f580153c028a7d60001900a29f58
noncomputable def c308tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 516071089248596) c308tlll c308tllr
noncomputable def c308tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xc40100054a7d03dd1575529f40f7455d2000001004055d28a29f587553ca28a7d60001928a29f5855d64a28a7d61d55d28a29f58
noncomputable def c308tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1574a29f4195575528a7d03d00000a29f4195d55d0da4e02155d5800002835d2040000da1d0157436938084001528a7d03d
noncomputable def c308tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2097202177) c308tlrl c308tlrr
noncomputable def c308tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 5837542301528) c308tll c308tlr
noncomputable def c308trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x153d600a28a7d01958000a29f5d65600028a7d55d58000a29f5575528a7d07500054029f41d5575500a7d07500054a29f41d553d600028a7d
noncomputable def c308trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1000003439575628a28a7d7481000001c08065628a28a7d75958028a29f5575600a28a7d54f58a28a29f5d65628a28a7d
noncomputable def c308trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 6966447606397) c308trll c308trlr
noncomputable def c308trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x7553c029f590c055d000008030153c029f590c055d0da3558200000000d544800007d03551255d8000da3539d55d0da35582
noncomputable def c308trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x75574000359ad575928a7d64301574a29f590dd54f28a7d64355d64029f590c055d00a7d6430153ca29f590c001928a7d643
noncomputable def c308trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 107385181763) c308trrl c308trrr
noncomputable def c308tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 17883729166) c308trl c308trr
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 516071067471973) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0xa29f00a7c00da29f40a28a00a28000a0000c0000), (unpackWindows 11 3 6 0x1d55d01575575900065575500055d54f0153d5748748100000), c308t⟩
theorem c308tlll_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tlll.values = true := by
  decide +kernel
theorem c308tllr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tllr.values = true := by
  decide +kernel
theorem c308tll_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 516071089248596) c308tlll c308tllr (by decide +kernel) c308tlll_closed c308tllr_closed
theorem c308tlrl_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tlrl.values = true := by
  decide +kernel
theorem c308tlrr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tlrr.values = true := by
  decide +kernel
theorem c308tlr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2097202177) c308tlrl c308tlrr (by decide +kernel) c308tlrl_closed c308tlrr_closed
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 5837542301528) c308tll c308tlr (by decide +kernel) c308tll_closed c308tlr_closed
theorem c308trll_closed : every (GhostNGram.checkLocal c308M c308S 2) c308trll.values = true := by
  decide +kernel
theorem c308trlr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308trlr.values = true := by
  decide +kernel
theorem c308trl_closed : every (GhostNGram.checkLocal c308M c308S 2) c308trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 6966447606397) c308trll c308trlr (by decide +kernel) c308trll_closed c308trlr_closed
theorem c308trrl_closed : every (GhostNGram.checkLocal c308M c308S 2) c308trrl.values = true := by
  decide +kernel
theorem c308trrr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308trrr.values = true := by
  decide +kernel
theorem c308trr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 107385181763) c308trrl c308trrr (by decide +kernel) c308trrl_closed c308trrr_closed
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 17883729166) c308trl c308trr (by decide +kernel) c308trl_closed c308trr_closed
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 2) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 516071067471973) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 187417497
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc073013c0700100c0c3030f0301
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f0f200f8032c3040cdc3340f2
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 187433497
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c1033700100c0c3030f00c1
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0fc0303cb0f200f8303
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 187513497
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f700100c0c3030f00c1
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0fc0303cb0f200f83c3
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 251409497
noncomputable def c312tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c3c0f3f03c00cf3f330000c330303ccc0303c
noncomputable def c312tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cbfccdf00c83ccdfccf000c1f0334fccd
noncomputable def c312tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c312tll c312tlr
noncomputable def c312trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33e000f8c03ef00f8fcf23c3cbf0f20f3cbfcf2
noncomputable def c312trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff30c3cc33f30cf0c33c00ff0030c30ff0c3
noncomputable def c312tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246590) c312trl c312trr
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x3f3c3f00), c312t⟩
theorem c312tll_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tll.values = true := by
  decide +kernel
theorem c312tlr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tlr.values = true := by
  decide +kernel
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c312tll c312tlr (by decide +kernel) c312tll_closed c312tlr_closed
theorem c312trl_closed : every (GhostNGram.checkLocal c312M c312S 2) c312trl.values = true := by
  decide +kernel
theorem c312trr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312trr.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246590) c312trl c312trr (by decide +kernel) c312trl_closed c312trr_closed
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 2) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 251417497
noncomputable def c313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00f0f200fb03203370cd03c80c13c07f010c0403030c0c3ccc070c1
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c313t⟩
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  decide +kernel
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 251433497
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0f3033c0fc03c3c803e0c0f03203370cd030403030c0c3cc3040f2
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 507409497
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c0f200f8c03030400d00c003c30f0c0d
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 507417497
noncomputable def c316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ef00c03230340cd03c83010304c3c00c0c30000400d
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c316t⟩
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  decide +kernel
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 507425497
noncomputable def c317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c803e030403030f0c0d
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c317t⟩
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  decide +kernel
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 8315361497
noncomputable def c318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc03f00c00f03040f200c003c30f003e
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c318t⟩
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  decide +kernel
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 10875361497
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f00fbc03030403030f00f2
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 21115361497
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03ef00c0c100c0c3c03f00f2
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 763409497
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf303c8ccdf33403efcf033c3cf0c3c00c3c30f0f00c1
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 763417497
noncomputable def c322tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2e9b807c9b0012bc6726c004a807c9b003aa01f26c2a9b807c9b0aa6e0001232e9b800048c00000000602e9380001808ece00006000088000dac
noncomputable def c322tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3abc6713300ea807c4ccaa6e01f1332e9b807c4cc03abc9f26c2a9bf27c9b0aa6fc6726c2e9bf19c9b0012bc9f26c2e9bf27c9b0
noncomputable def c322tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63067244976) c322tlll c322tllr
noncomputable def c322tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2a9b807c625ba6e01f189400072787114dd2000f87411d8003e1dba6fc9f13300000003201ba6fc6713300eaf27c4ccaa6fc9f13300007198201
noncomputable def c322tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d3e33154000727873900003e33114007338cc55aa6fc9f1896e9bf27c625aa6fc671896e9bf19c62503abc9f18940007198739
noncomputable def c322tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63067244069) c322tlrl c322tlrr
noncomputable def c322tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2928078865612) c322tll c322tlr
noncomputable def c322trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d54cf8ce5d4dd33e339753748f8ce5d7552ce33975374b38ce5d00093e4f1540074f93c55001c3e4f1540023393c55001cce4f155d548f8ce5d
noncomputable def c322trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1c3e32b88002000058e0000002e2480020f8cae275533e4f975374cf93e5d4dd23e4f975d54b393e5d4dd2ce4f974008807c66d
noncomputable def c322trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2015563955805) c322trll c322trlr
noncomputable def c322trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13748003bf375523e32fcd374800038304760000e0dd548003bf3001c3e4eb880073393ae2001cce32b880024f8cae2001d3e32b880074f93ae2
noncomputable def c322trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4dd33e4efcdd54b393bf34dd2ce4efcdd54cf93bf34dd33e32fcdd548f93bf37552ce32fcd374b38cbf375533e32fcd3748f93bf3
noncomputable def c322trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1336959093747) c322trrl c322trrr
noncomputable def c322tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590924514) c322trl c322trr
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 553204821) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1c9f38ce007c9f26ce4c7c9cf8c67183e300018000), (unpackWindows 10 3 5 0x11ddd37aa6e0754008800e4dd2eaa40020000), c322t⟩
theorem c322tlll_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tlll.values = true := by
  decide +kernel
theorem c322tllr_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tllr.values = true := by
  decide +kernel
theorem c322tll_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63067244976) c322tlll c322tllr (by decide +kernel) c322tlll_closed c322tllr_closed
theorem c322tlrl_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tlrl.values = true := by
  decide +kernel
theorem c322tlrr_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tlrr.values = true := by
  decide +kernel
theorem c322tlr_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63067244069) c322tlrl c322tlrr (by decide +kernel) c322tlrl_closed c322tlrr_closed
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2928078865612) c322tll c322tlr (by decide +kernel) c322tll_closed c322tlr_closed
theorem c322trll_closed : every (GhostNGram.checkLocal c322M c322S 2) c322trll.values = true := by
  decide +kernel
theorem c322trlr_closed : every (GhostNGram.checkLocal c322M c322S 2) c322trlr.values = true := by
  decide +kernel
theorem c322trl_closed : every (GhostNGram.checkLocal c322M c322S 2) c322trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2015563955805) c322trll c322trlr (by decide +kernel) c322trll_closed c322trlr_closed
theorem c322trrl_closed : every (GhostNGram.checkLocal c322M c322S 2) c322trrl.values = true := by
  decide +kernel
theorem c322trrr_closed : every (GhostNGram.checkLocal c322M c322S 2) c322trrr.values = true := by
  decide +kernel
theorem c322trr_closed : every (GhostNGram.checkLocal c322M c322S 2) c322trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1336959093747) c322trrl c322trrr (by decide +kernel) c322trrl_closed c322trrr_closed
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590924514) c322trl c322trr (by decide +kernel) c322trl_closed c322trr_closed
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 2) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 553204821) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 827409497
noncomputable def c323tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc3c00cf3f03c0f0f0fc3cfccc0303c000c330303ccc0f03c
noncomputable def c323tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc34f00dfc034f30d00307f0c13ccf3f33cfc007fcc1
noncomputable def c323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c323tll c323tlr
noncomputable def c323trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ef00fbf0f23f3cbfcf2f00c800f20f334fccdff334f0f2
noncomputable def c323trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3cff0f30f3ccfcf3fcccc30f33c0cff0333ccccf0f3
noncomputable def c323tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246590) c323trl c323trr
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x3f3c3f00), c323t⟩
theorem c323tll_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tll.values = true := by
  decide +kernel
theorem c323tlr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tlr.values = true := by
  decide +kernel
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c323tll c323tlr (by decide +kernel) c323tll_closed c323tlr_closed
theorem c323trl_closed : every (GhostNGram.checkLocal c323M c323S 2) c323trl.values = true := by
  decide +kernel
theorem c323trr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323trr.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246590) c323trl c323trr (by decide +kernel) c323trl_closed c323trr_closed
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 2) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 827417497
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc073013c07c0100c0c3030f0301
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf0f200fb032c3040cdc3340f2
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 827433497
noncomputable def c325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370c13307cc1f0f3c0100c0c3030f00c1
noncomputable def c325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccfc330ccf333f3c803e03cb0f233cb03e
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c325t⟩
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tl.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tr.values = true := by
  decide +kernel
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 891417497
noncomputable def c326tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5e6e3d7975179bd75eab8042e3d7975004bd75eab8042eed7aae179bbb5eab8042f5d7aae179b8f5eab8012e3d7aae010b8f5eab85e6e000163000000001805a4e0000603a93800018000260003ad004bbb5eab8
noncomputable def c326tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x179bbb5e72d5e6e3d79cb410bbb5e72d04fa01ebc96175807af25cdd601ebc9410b8f5e72dbad2000f47400079da2010001eaea04579bd75e5d45e6eed7975010bd75e5d40000000c8067d48003d1d
noncomputable def c326tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71868736980) c326tll c326tlr
noncomputable def c326trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9f520000e080098f5e775bad20000e0a175fabaf6585d7e76bd97375f9daf65cdd7eaebd940086bd5d5dbaf3af3b5740026bd5d5d0001af3b53579bd75e72d0001e76a1040007aba8410021af3b576ebcebd5d5d
noncomputable def c326trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3375fabacfbcdd7e76b3ee175fabacfbcdd601eb3ec13e800048385d601eb3ee175f9dacfbbaf3af56faaebcebcebea0021af56fa80026bcebea0000003664aebc8003bea0021af3afab3758000483
noncomputable def c326tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872590) c326trl c326trr
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71898097453) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2baf3b5e1ebdeaebced007ad7abaf380018000), (unpackWindows 12 3 5 0x4fb75e579b821700260043375c2eb9f5375a40020000), c326t⟩
theorem c326tll_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tll.values = true := by
  decide +kernel
theorem c326tlr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tlr.values = true := by
  decide +kernel
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71868736980) c326tll c326tlr (by decide +kernel) c326tll_closed c326tlr_closed
theorem c326trl_closed : every (GhostNGram.checkLocal c326M c326S 2) c326trl.values = true := by
  decide +kernel
theorem c326trr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326trr.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872590) c326trl c326trr (by decide +kernel) c326trl_closed c326trr_closed
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 2) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71898097453) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 12603361497
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f00cc03e03fbc3303c80c10f04c3c00c00f033f03f2
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 25403361497
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf83c103c83f233f0ffc00c03f030f00c1
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0ffbc330fcccff
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 1147409497
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0304ccd0f3433c00c033030f0f3c
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcff3300f833ef0cccf3
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 1147425497
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3300f833efcccccd3f34f3c00c0c3c03040f2
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 5051361497
noncomputable def c331tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc80400025b1382dcf6d8b6750f3d80009e4dcf60002790f3d812d9d4dcf604b6750003812d9c40000000060000780009ac000ed8b6710f3db62d9d4
noncomputable def c331tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e0025b38f3d80096cedcec04b6b18f3b362dac6dcecd8b6b1b73b0000ca6000004b62f8000362d89e00080001638000000b7923cec0003298f3b012dac6
noncomputable def c331tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73077634) c331tll c331tlr
noncomputable def c331trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e6006776a7b98019dda9ee696d7768079c5b5dda9ee716d7768f3dc5b16cedcf716c5b3b73da5b16ce000e96c5b38f3da5b16ce000f16c5b38079a5b5dda
noncomputable def c331trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x79c5b1b379ee716c6cde7b98009b3701e696c6cde7b9a5b1b3703e6000120e7b980004839ee604b63b8079b62d8ee9ee6d8b63b80798009b37
noncomputable def c331tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32616143086) c331trl c331trr
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3796080039630) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x22d8a5b16c5a04b40048000), (unpackWindows 7 3 5 0x1b9ecf3dcf7301e6003c0038000), c331t⟩
theorem c331tll_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tll.values = true := by
  decide +kernel
theorem c331tlr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tlr.values = true := by
  decide +kernel
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73077634) c331tll c331tlr (by decide +kernel) c331tll_closed c331tlr_closed
theorem c331trl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trl.values = true := by
  decide +kernel
theorem c331trr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trr.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32616143086) c331trl c331trr (by decide +kernel) c331trl_closed c331trr_closed
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 2) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3796080039630) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 15291361497
noncomputable def c332tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf3ab72d9e4000edcb6710f3a812d9e4acea04b679000780009ac00000000600f3a8000ba4acea0002e90003812d9c4
noncomputable def c332tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3a5b96ce0000dcb6278000012d8be001e0025b38002000058e0000000c80400025b1382000196c4e08000000b792
noncomputable def c332tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2970698832356) c332tll c332tlr
noncomputable def c332trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf3a80096de9d6604b7358079b72dcd69d66dcb735ab3ae5b96ceacea96e5b38003e5b96ce3ceb96e5b38079812dcd6
noncomputable def c332trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9d6796e6ade759a5b9ab701e796e6ade7598009ab703e6000120e75b800048301e60026adc079a5b9ab7
noncomputable def c332tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2970641012446) c332trl c332trr
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1046535182030) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x32dca5b96e5a04b40048000), (unpackWindows 7 3 5 0x159d4f3aceb301e6003c0038000), c332t⟩
theorem c332tll_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tll.values = true := by
  decide +kernel
theorem c332tlr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tlr.values = true := by
  decide +kernel
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2970698832356) c332tll c332tlr (by decide +kernel) c332tll_closed c332tlr_closed
theorem c332trl_closed : every (GhostNGram.checkLocal c332M c332S 2) c332trl.values = true := by
  decide +kernel
theorem c332trr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332trr.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2970641012446) c332trl c332trr (by decide +kernel) c332trl_closed c332trr_closed
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 2) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1046535182030) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 17851361497
noncomputable def c333tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fbf0fe000fbf03e0c3f800c1003c833fc000c0303c0fff00ff2
noncomputable def c333tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffffffe3c0ccf0ff03ff83ffe0cff8f3fefcff8fffe
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c333t⟩
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tl.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tr.values = true := by
  decide +kernel
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 2) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 8955361497
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e03040f200f833c00c033030f0f3c
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3cff3fccccf3f3cfff3
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 11515361497
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fcf3f0cff33ffcc0f200f8f3c00c0c3c030433e
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 17915361497
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fefc3fbf03e000f8f03e0c3f800c1003c833fc000c0303c0fff00ff2
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffcffff3c0cc30ff3c3fc3ffe3fffbf3fe0cff8f3fe03ffbfffe
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 2) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 21755361497
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc03ef0cc0c100c0c3c0ff00f2
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 1787361597
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03c803e030c30100c003c30f00c1
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 9019361597
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf03c803e0c0403030f00c1
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 11707361597
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00f8303030403030f00f2
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 11771361597
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00f8303030403030f00f2
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 18363361597
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc0f200c0c3c030403e
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 19003361597
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3ffc3303c803ef3f003030f0cfc0304c3f
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 24827361597
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff0fc803e0f0c3010304cfc00c0c3c3ff00f2
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 11963553217
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e000f00330340cd00c0c3003040f2
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 24763553217
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334c0d3c34f3000c0c300cc00c1
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff0c300ff30300f833ec00c0c3
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 8315553217
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300c0f200c00c1303403e
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 21115553217
noncomputable def c348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f340f23034ccd0f34ff00304cf000c00f00fc03c1
noncomputable def c348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ffc00cc0300f80fe0ff803f
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c348t⟩
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tl.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tr.values = true := by
  decide +kernel
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 21243553217
noncomputable def c349tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0c3c0cf000c0c3003c3cf0
noncomputable def c349tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccd3f07fc1c3043c1cf04c0d
noncomputable def c349tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c349tll c349tlr
noncomputable def c349trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfb3f23fcbff203cb0f2cf34fcdff343f2
noncomputable def c349trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc0cc03fc3f83fecffb03f
noncomputable def c349tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c349trl c349trr
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c349t⟩
theorem c349tll_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tll.values = true := by
  decide +kernel
theorem c349tlr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tlr.values = true := by
  decide +kernel
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c349tll c349tlr (by decide +kernel) c349tll_closed c349tlr_closed
theorem c349trl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349trl.values = true := by
  decide +kernel
theorem c349trr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349trr.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c349trl c349trr (by decide +kernel) c349trl_closed c349trr_closed
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 8955553217
noncomputable def c350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfccff3c3cf033cccccf300f8f0d03c80c100c0330303433e
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c350t⟩
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  decide +kernel
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 21755553217
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd03c8c0d33343cd3fc00c100c0cf00fc03c1
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc0cccf300f80fe0ffb03f
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 763569297
noncomputable def c352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ff00030f3000c0c300cc0cf0
noncomputable def c352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc33e00cc0f23c340cd0f3403e
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c352t⟩
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tl.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tr.values = true := by
  decide +kernel
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 763569497
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304f3cfcf3c3c00c3c3000f033c
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cc03e3337ccd03c8c33
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 507569597
noncomputable def c354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0f200f80c100c003c0c04c0d
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c354t⟩
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  decide +kernel
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 14395593217
noncomputable def c355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03e0c0c0c330340cd00c0c3003040f2
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c355t⟩
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  decide +kernel
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 443633337
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0f200f80c100c000c3030c3d
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 443633377
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c803e03040303030c3d
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 14651633217
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03f3c00cf03f0c0f803f2000f800fefc3f430fd3c3f400c1000c3f0300c0f400f2
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 2) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 11003633217
noncomputable def c359tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fd3c3f400c10c0f43c3dfccc3f0f0000c3f030ff0c3fcf0
noncomputable def c359tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f8003e0c0f8f03e003c803f23f3f433fd3cff40ff2
noncomputable def c359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c359tll c359tlr
noncomputable def c359trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0cc3cfe00ff8f033003f830fe3f0f8333e3ccf80cfe
noncomputable def c359trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff33cf0cffc33cfccfff03cf30f3c03ff00f3f03ff30f
noncomputable def c359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62259) c359trl c359trr
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c359t⟩
theorem c359tll_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tll.values = true := by
  decide +kernel
theorem c359tlr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tlr.values = true := by
  decide +kernel
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c359tll c359tlr (by decide +kernel) c359tll_closed c359tlr_closed
theorem c359trl_closed : every (GhostNGram.checkLocal c359M c359S 2) c359trl.values = true := by
  decide +kernel
theorem c359trr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359trr.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62259) c359trl c359trr (by decide +kernel) c359trl_closed c359trr_closed
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 2) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 23803633217
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f3f4ffd03c8c3d00c3c300304cfd
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fcffe33fbcfe0ffbffe
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 1083633337
noncomputable def c361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0cc03e0cfbf333cf40c130f4ccc00c030c3f300f2
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c361t⟩
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  decide +kernel
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 1083633377
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3300f833efcccc3d3cf4fcc00c0ccc03040f2
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 14139649297
noncomputable def c363tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22e4dd775b804a375dd6e012880775b84b9201dd6e22e480775b84b9375dd6e0000001593400003bd64d22e48000180000000006012e4800018004a200006000002ef5934
noncomputable def c363tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xeeb2010000bbac804128aeeb75c4b92bbadd722e4aeeb75c0000000c8052e48eeb75c8b923badd722e4800375c000175dd7212e4800375c04a2000dd701288eeb75c
noncomputable def c363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 488904) c363tll c363tlr
noncomputable def c363trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2000038e0000001da480090eebbc5945cbbaee940090003bc50024bbaef15c970eebba5945c3baee95c970003ba5001a01dea74006dd77a9d945c000ee95c972eebba5
noncomputable def c363trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2401de35c0095d778d7725d75dd2be5175d774af0024000235e517000048f725c01dd2bc0025d773ae0000bb9da4800200773ae725c000123e51700774af
noncomputable def c363tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15627922) c363trl c363trr
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1744833181) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2ebb80775dd63bac0018000), (unpackWindows 7 3 5 0x48128ca2e725d17252e48000), c363t⟩
theorem c363tll_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tll.values = true := by
  decide +kernel
theorem c363tlr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tlr.values = true := by
  decide +kernel
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 488904) c363tll c363tlr (by decide +kernel) c363tll_closed c363tlr_closed
theorem c363trl_closed : every (GhostNGram.checkLocal c363M c363S 2) c363trl.values = true := by
  decide +kernel
theorem c363trr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363trr.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15627922) c363trl c363trr (by decide +kernel) c363trl_closed c363trr_closed
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 2) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1744833181) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 187649397
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30303c803e03040300330c3d
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 251649397
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30303c803e03040300330c3d
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 571649397
noncomputable def c366t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0c0c3e00c0cc0f2030c800f2000f83c3d0c0f7303d0cc04003000330c0cc003073c3d
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c366t⟩
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 2) c366t.values = true := by
  decide +kernel
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 507649597
noncomputable def c367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf83c33ff40f20fc80c130f43fc00c00fc0c04cfd
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c367t⟩
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  decide +kernel
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 9019673217
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf03c803e03040300c04c3d
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 14139673437
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffc03ef3f40f203fcc3df3f00c1f0f0030f0c0c3c33f0cfd
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 18683673217
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfbcfd03c8c3d00c3c300304cfd
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 3003841297
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0c13307cc1c03300100c303000300c1
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f000cc03303c03ec3c8cf2f3cb03e
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 3003841337
noncomputable def c372tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0007000c30007c030000c30030300c0000c
noncomputable def c372tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00c8f0c1fc30430c1c0304c0c1f030730c1
noncomputable def c372tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c372tll c372tlr
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc03f300f3c03c3003300fbc03e0c03c003e3c3cbf0f20c3cb00f2303cbc0f2cc3cb003e
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c372t⟩
theorem c372tll_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tll.values = true := by
  decide +kernel
theorem c372tlr_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tlr.values = true := by
  decide +kernel
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c372tll c372tlr (by decide +kernel) c372tll_closed c372tlr_closed
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 2) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 3003841357
noncomputable def c373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f00f8c0303c8032c0cb0f20307001300700c00c000c00070c1
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c373t⟩
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  decide +kernel
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 3003841377
noncomputable def c374tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xfa73a5d0f66235a9643d99ad6a590008a1ce97401ec8d3a51007b6b4e94400000000602362000891c046c043a510f66011a964
noncomputable def c374tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1ec8d4a2c8000000b892046c044a24800039d2a9e8d880000e080003a553820000000c80407b21ce64901eda739924002000058e
noncomputable def c374tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75967234561) c374tll c374tlr
noncomputable def c374trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb332046b4eec43800040300220002cbeccc8008d3b0000e74ab18008a1d2eda3d98043b2e8f66234ecba3d99ad3b2e8003e9d2eda
noncomputable def c374trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b9d2b573da20469d2cf68a35a74b3da3ad69d2c07ea34e74bb333ad6b4ee368800874b047a0439d2c07eeb4e74b
noncomputable def c374tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3078589099323) c374trl c374trr
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33130096818) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1ad691ad011a73a5ad391a769ce439c04380040000), (unpackWindows 7 3 5 0x8d807b00113d98001e3620000), c374t⟩
theorem c374tll_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tll.values = true := by
  decide +kernel
theorem c374tlr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tlr.values = true := by
  decide +kernel
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75967234561) c374tll c374tlr (by decide +kernel) c374tll_closed c374tlr_closed
theorem c374trl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trl.values = true := by
  decide +kernel
theorem c374trr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trr.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3078589099323) c374trl c374trr (by decide +kernel) c374trl_closed c374trr_closed
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 2) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33130096818) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 3003841557
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c304cc1f30700100c003cc0f00c1
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc03303c03ec3c8cf2f3cb03e
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 3003841577
noncomputable def c376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f300cc0ff3cb0f233c803e00c80c1c30703c00c003cc0040f2
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c376t⟩
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  decide +kernel
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 3067889217
noncomputable def c377tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0307c00100307c030000c30030300c0c001
noncomputable def c377tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00c8000dc0034f0c1f030430c1cc307f0c1
noncomputable def c377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49345) c377tll c377tlr
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc03f300f3c03c3003300fbc03e0c03c003e3c3cbf0f20c3cb00f2303cbc0f2cc3cb003e
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c377t⟩
theorem c377tll_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tll.values = true := by
  decide +kernel
theorem c377tlr_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tlr.values = true := by
  decide +kernel
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49345) c377tll c377tlr (by decide +kernel) c377tll_closed c377tlr_closed
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 2) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 3131841217
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0fc0fbcf200f8c03c3c803203c80c100c3001c304cf2
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 3323905217
noncomputable def c379tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc334c0c1f030400c1000c0f0303000700c1
noncomputable def c379tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c80cf2c33c8c0f2c00c800f2c03cbc0f2
noncomputable def c379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c379tll c379tlr
noncomputable def c379trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cfb003e00cfbfcf20f3cb3cf23f3c8003e
noncomputable def c379trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc3f330f3cc3f300ff0cf830330c03c330f
noncomputable def c379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c379trl c379trr
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249074) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c379t⟩
theorem c379tll_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tll.values = true := by
  decide +kernel
theorem c379tlr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tlr.values = true := by
  decide +kernel
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c379tll c379tlr (by decide +kernel) c379tll_closed c379tlr_closed
theorem c379trl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trl.values = true := by
  decide +kernel
theorem c379trr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trr.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c379trl c379trr (by decide +kernel) c379trl_closed c379trr_closed
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 2) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249074) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 3323913217
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f30f30cf0f200f8c0f00cb0c1333700100c3c3003040f2
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 3323945217
noncomputable def c381tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc0f70fd33f40c100c3c30c0070c1
noncomputable def c381tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcb3f23fcb0f200c8c3203c83f2
noncomputable def c381tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c381tll c381tlr
noncomputable def c381trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffbcfe0ffb0fe30fbc3e03f8cfe
noncomputable def c381trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3cc0ffff8c33f0ccccf
noncomputable def c381tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c381trl c381trr
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c381t⟩
theorem c381tll_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tll.values = true := by
  decide +kernel
theorem c381tlr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tlr.values = true := by
  decide +kernel
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c381tll c381tlr (by decide +kernel) c381tll_closed c381tlr_closed
theorem c381trl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381trl.values = true := by
  decide +kernel
theorem c381trr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381trr.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c381trl c381trr (by decide +kernel) c381trl_closed c381trr_closed
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 3323977217
noncomputable def c382tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f07cc10f073c103070c100c3c30c004cc1
noncomputable def c382tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32cff4ffdfff7cfdc0f70fd33f43fd
noncomputable def c382tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c382tll c382tlr
noncomputable def c382trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbff200fb03e0fcb3f2c3c8cf2f3c8ff2
noncomputable def c382trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0f0ffb3fe30cfc0f
noncomputable def c382tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c382trl c382trr
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c382t⟩
theorem c382tll_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tll.values = true := by
  decide +kernel
theorem c382tlr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tlr.values = true := by
  decide +kernel
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c382tll c382tlr (by decide +kernel) c382tll_closed c382tlr_closed
theorem c382trl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382trl.values = true := by
  decide +kernel
theorem c382trr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382trr.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c382trl c382trr (by decide +kernel) c382trl_closed c382trr_closed
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 3323985217
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2c3c8cf200cbcfdcff40f2c3f70c1c0f700100c3c300304cfd
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03cc33303cccf3ff83fecffbff2cfc8ff200fbffe
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 3643841337
noncomputable def c384tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c13030700cc3000400c130cc3c330000c00330c0cc000cc
noncomputable def c384tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf2c03c8fcc1ff3070032f33043cc1033070cc1333073cc1
noncomputable def c384tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245953) c384tll c384tlr
noncomputable def c384trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ec00fb3cf23f3cbfcf2333cbccf2f03c80cf2c33c83cf2
noncomputable def c384trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc3c330fccc3cf30f0c0cc300fc0cf8c33ef0cfb300f
noncomputable def c384tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c384trl c384trr
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c384t⟩
theorem c384tll_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tll.values = true := by
  decide +kernel
theorem c384tlr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tlr.values = true := by
  decide +kernel
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245953) c384tll c384tlr (by decide +kernel) c384tll_closed c384tlr_closed
theorem c384trl_closed : every (GhostNGram.checkLocal c384M c384S 2) c384trl.values = true := by
  decide +kernel
theorem c384trr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384trr.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c384trl c384trr (by decide +kernel) c384trl_closed c384trr_closed
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 2) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 3643841357
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f00f8c3303cb0c100cb0f23c04301cc070cc00c00ccc0040c1
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 3707889217
noncomputable def c386tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0c10330400c1c0304c0c130cc3c330000c00330c0cc0c001
noncomputable def c386tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf2c03c800cdc03370032cf304fcc133307ccc10f307fcc1
noncomputable def c386tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199873) c386tll c386tlr
noncomputable def c386trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ec00fb3cf23f3cbfcf2333cbccf2f03c80cf2c33c83cf2
noncomputable def c386trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc3c330fccc3cf30f0c0cc300fc0cf8c33ef0cfb300f
noncomputable def c386tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c386trl c386trr
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c386t⟩
theorem c386tll_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tll.values = true := by
  decide +kernel
theorem c386tlr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tlr.values = true := by
  decide +kernel
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199873) c386tll c386tlr (by decide +kernel) c386tll_closed c386tlr_closed
theorem c386trl_closed : every (GhostNGram.checkLocal c386M c386S 2) c386trl.values = true := by
  decide +kernel
theorem c386trr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386trr.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c386trl c386trr (by decide +kernel) c386trl_closed c386trr_closed
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 2) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 3771849217
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f200c80f2c3cb0c100c3001030700d
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30ccc0f333c0fe3fcbff200fb0fe
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 3771889217
noncomputable def c388tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa3680002c9400066198350368000080400000032010001980c804006db30cd06d1b6cc3340006c330cd00000000060000043301806d1b0cc3341b468016cd0
noncomputable def c388tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x80001638002433058ea3680001d65b4200003826d1c0000e0a8da661974103680b65d068da02d9835a36998660d40da02d983503699865d068da02d9741
noncomputable def c388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58625988661) c388tll c388tlr
noncomputable def c388trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x36804cdaea8da01336baa369982dae80da02cb6baa3680b2dae9b42000999e6d1c00266780da01336920000002da48000660b692a36804cda480da660b6ba
noncomputable def c388trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b468016a2f6d1a002693db46c330a2f001b6cc28bdb46db30a2fa38e000120c0068000a2f6d1d6cc1799b4700165e6a10e000120c006c330a2f
noncomputable def c388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1874555241958) c388trl c388trr
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 632489358) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xb6730c8016b6610cc00048000), (unpackWindows 7 3 5 0x146d00da368e6d1a0035b420000), c388t⟩
theorem c388tll_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tll.values = true := by
  decide +kernel
theorem c388tlr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tlr.values = true := by
  decide +kernel
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58625988661) c388tll c388tlr (by decide +kernel) c388tll_closed c388tlr_closed
theorem c388trl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trl.values = true := by
  decide +kernel
theorem c388trr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trr.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1874555241958) c388trl c388trr (by decide +kernel) c388trl_closed c388trr_closed
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 2) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 632489358) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 3771969217
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x36997e5f1400066398b503680be62d68da0000ba50000000c8040006623201000197e62d5b468017cd0001b7cbf340006df31cd0001afcbf34000000001800000fcc46000004731180001b1cbf3400da0000201
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6d1a002693c006c731a2f001b7cc68bc0068000a2f6d08002667a8438000483001afcc68bc000662b69200097cc5638000000b6920008fcc56380da02f97c56d080000e08002000058e00091cc56380da0133692
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58626119621) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x5f398e72fc8017be631cc5f98df2f8e5efcbc0048000), (unpackWindows 5 3 5 0x1b46d1a0035b420000), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 2) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58626119621) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 3835889217
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbcc1003403203070c100c3030c004cc1
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf303fc0f033f03e33cbcf200f8c33
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 3835969217
noncomputable def c391tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f1dcf760007c771dd8001f3dc7761f620019dd000000000600000477318000013dcc601f678011dd8
noncomputable def c391tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3ec08ee3340006e3b9bd0001b9ee6f6c4a0000ca50000000c8040006e6320103ec0ced8440fb023b9bd
noncomputable def c391tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67377299969) c391tll c391tlr
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7d9e0066cbc007c773b2f001f3dcecbdf620009a1f7d9800657bac438000483001e0002cbc0006e6b79200093dcd638000000b792000800016380fb6e7b8cdb3ec0002395f62000038200091dcd6380fb032b7b2
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67492886733) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x373dee3b047600667b9c7739ee31dc40088000), (unpackWindows 5 3 5 0x1f67d9e003df620000), c391t⟩
theorem c391tll_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tll.values = true := by
  decide +kernel
theorem c391tlr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tlr.values = true := by
  decide +kernel
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67377299969) c391tll c391tlr (by decide +kernel) c391tll_closed c391tlr_closed
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 2) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67492886733) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 4283841297
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c304cc1f30700c00c303000300c1
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f000cc03303c03ec3c8cf2f3cb03e
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 4283841357
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f00f8c0303c8032c0cb0f20307001300700c00c000c00070c1
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 4283841397
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330030c03c003e0000c300300304c032000c0000c3003000f2
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 2) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 4283841557
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8cc1f3040c100c003cc0f30c1
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc03303c03ec3c8cf2f3cb03e
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 4283841597
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c8ccf2300c800f2303c8c33c00304c03c000c0033000cf00cc1
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fccc3f3cc30c03f300fcc30c0cc300cfb30030c30c3cc3
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 2) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part123
