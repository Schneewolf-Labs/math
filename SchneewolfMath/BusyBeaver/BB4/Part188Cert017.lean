import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part188
noncomputable def c2542M : Machine 4 := unpackMachine4 16727103217
noncomputable def c2542tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5c960461f04065e1fa7c932e000230b64b80008c2d01960461f0400061fa7990001a7e9e640000003281000000006016ca000018000000461e640030008c2d
noncomputable def c2542tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x32e48c3f4ba4b9230fd2e01960001039705800040e000c8c3f4b8000006530200008c3cc08cb60003bd10197a7e9f25725e9fa7c992d8000ef440003f4f302
noncomputable def c2542tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1590717032393) c2542tll c2542tlr
noncomputable def c2542trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc000d65ccb60000a235c968c3e5a8065bf4f96a5c96fd3e5a806580086625c960021988065807783232e4fd3f4ba4b93f4fd2e5c9601de0c8065a30f96a
noncomputable def c2542trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcb800035df92e0000d77c00369fa5bf32e5a7e96fe4b969fa5bf000d87e96fccb961fa5bf000c04616fccb901185bf92e404616fe4b961fa5bf
noncomputable def c2542tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2522756418083) c2542trl c2542trr
noncomputable def c2542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 871693614) c2542tl c2542tr
noncomputable def c2542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xd3f587e808c3f4f461e00200018000), (unpackWindows 10 3 5 0x24b9197292e065c24b6196c5c96032c0030000), c2542t⟩
theorem c2542tll_closed : every (GhostNGram.checkLocal c2542M c2542S 2) c2542tll.values = true := by
  decide +kernel
theorem c2542tlr_closed : every (GhostNGram.checkLocal c2542M c2542S 2) c2542tlr.values = true := by
  decide +kernel
theorem c2542tl_closed : every (GhostNGram.checkLocal c2542M c2542S 2) c2542tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1590717032393) c2542tll c2542tlr (by decide +kernel) c2542tll_closed c2542tlr_closed
theorem c2542trl_closed : every (GhostNGram.checkLocal c2542M c2542S 2) c2542trl.values = true := by
  decide +kernel
theorem c2542trr_closed : every (GhostNGram.checkLocal c2542M c2542S 2) c2542trr.values = true := by
  decide +kernel
theorem c2542tr_closed : every (GhostNGram.checkLocal c2542M c2542S 2) c2542tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2522756418083) c2542trl c2542trr (by decide +kernel) c2542trl_closed c2542trr_closed
theorem c2542t_closed : every (GhostNGram.checkLocal c2542M c2542S 2) c2542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 871693614) c2542tl c2542tr (by decide +kernel) c2542tl_closed c2542tr_closed
noncomputable def c2542 : VerifiedNonhalting4 := ⟨c2542M,
  GhostNGram.check_neverHalts c2542M c2542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2542t_closed)⟩
noncomputable def c2543M : Machine 4 := unpackMachine4 17367103217
noncomputable def c2543tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1f4780789c1019f89f2704003000ad3d0001c9f26660d30003c25019e01e2705f0680789990000056a665f0b800018000000000601a6480001800000000ca04000627c999
noncomputable def c2543tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x19e0001438cf80f13e3600000194c080002b5330200013e4cc08cf80003c5da3e0000f174067f27c9d1019f89f2745f47e27c9d17d1fc9f2745f068000302
noncomputable def c2543tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2149600184769) c2543tll c2543tlr
noncomputable def c2543trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x19f3e4e9c9f47cf93a72019e002a1a80678f13a727d1e3c4e9c8cfa4f93e3ea3e93e4f8fa8fa0f13e3e000c3c4f8f8cfa0f13e3e000d3e4f8f9f478003862
noncomputable def c2543trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x33e9c9f1f3e8fa727c7cf33e989f1f3e8fa627c7cf000dc9f1f3e8fa00787cf000c0569f3ccf80000baba3e00001a3c003000379733e801e1f3c003627c7cf
noncomputable def c2543tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2255663137923) c2543trl c2543trr
noncomputable def c2543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2815366872630) c2543tl c2543tr
noncomputable def c2543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x727cc4f8056803c4f931e2600280018000), (unpackWindows 10 3 5 0x28fa19f4a3e067c1f4780cf7c1b06980030000), c2543t⟩
theorem c2543tll_closed : every (GhostNGram.checkLocal c2543M c2543S 2) c2543tll.values = true := by
  decide +kernel
theorem c2543tlr_closed : every (GhostNGram.checkLocal c2543M c2543S 2) c2543tlr.values = true := by
  decide +kernel
theorem c2543tl_closed : every (GhostNGram.checkLocal c2543M c2543S 2) c2543tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2149600184769) c2543tll c2543tlr (by decide +kernel) c2543tll_closed c2543tlr_closed
theorem c2543trl_closed : every (GhostNGram.checkLocal c2543M c2543S 2) c2543trl.values = true := by
  decide +kernel
theorem c2543trr_closed : every (GhostNGram.checkLocal c2543M c2543S 2) c2543trr.values = true := by
  decide +kernel
theorem c2543tr_closed : every (GhostNGram.checkLocal c2543M c2543S 2) c2543tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2255663137923) c2543trl c2543trr (by decide +kernel) c2543trl_closed c2543trr_closed
theorem c2543t_closed : every (GhostNGram.checkLocal c2543M c2543S 2) c2543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2815366872630) c2543tl c2543tr (by decide +kernel) c2543tl_closed c2543tr_closed
noncomputable def c2543 : VerifiedNonhalting4 := ⟨c2543M,
  GhostNGram.check_neverHalts c2543M c2543S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2543t_closed)⟩
noncomputable def c2544M : Machine 4 := unpackMachine4 16727111217
noncomputable def c2544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0e000c00200c00f100343c2
noncomputable def c2544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2544t⟩
theorem c2544t_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544t.values = true := by
  decide +kernel
noncomputable def c2544 : VerifiedNonhalting4 := ⟨c2544M,
  GhostNGram.check_neverHalts c2544M c2544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2544t_closed)⟩
noncomputable def c2545M : Machine 4 := unpackMachine4 16727119217
noncomputable def c2545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff3038003003403003c43c2
noncomputable def c2545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2545t⟩
theorem c2545t_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545t.values = true := by
  decide +kernel
noncomputable def c2545 : VerifiedNonhalting4 := ⟨c2545M,
  GhostNGram.check_neverHalts c2545M c2545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2545t_closed)⟩
noncomputable def c2546M : Machine 4 := unpackMachine4 17047119217
noncomputable def c2546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff3038003003403003c43c2
noncomputable def c2546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2546t⟩
theorem c2546t_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546t.values = true := by
  decide +kernel
noncomputable def c2546 : VerifiedNonhalting4 := ⟨c2546M,
  GhostNGram.check_neverHalts c2546M c2546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2546t_closed)⟩
noncomputable def c2547M : Machine 4 := unpackMachine4 17367119217
noncomputable def c2547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c400d0c34cf000c0c303cc0ff0
noncomputable def c2547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00cc33303fccce0f08c0e3c38fce
noncomputable def c2547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2547tl c2547tr
noncomputable def c2547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2547t⟩
theorem c2547tl_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tl.values = true := by
  decide +kernel
theorem c2547tr_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tr.values = true := by
  decide +kernel
theorem c2547t_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2547tl c2547tr (by decide +kernel) c2547tl_closed c2547tr_closed
noncomputable def c2547 : VerifiedNonhalting4 := ⟨c2547M,
  GhostNGram.check_neverHalts c2547M c2547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2547t_closed)⟩
noncomputable def c2548M : Machine 4 := unpackMachine4 17687119217
noncomputable def c2548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff3f38f0e33380330f0800d0c340f100c00f00fc4c0e
noncomputable def c2548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2548t⟩
theorem c2548t_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548t.values = true := by
  decide +kernel
noncomputable def c2548 : VerifiedNonhalting4 := ⟨c2548M,
  GhostNGram.check_neverHalts c2548M c2548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2548t_closed)⟩
noncomputable def c2549M : Machine 4 := unpackMachine4 16663135237
noncomputable def c2549tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7e22000da84003000adbd0001caf2a640000db2a9900012af2a6406880036a17e220001171f8d8000ba801a20001173114000018000000000600d14000018001b60002ea00000003281
noncomputable def c2549tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x365530200015e54c0b0fc00178ed000c005e3b4cfc00178ed00000194c09f87cabcae1019fcaf2b85f878db2ae1c3f0002b6f40678db2ae1019f2af2b85f87f2bcae1
noncomputable def c2549tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 892279500221) c2549tll c2549tlr
noncomputable def c2549trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x19ed9571c9f87b655c72019e01b7128cfc006d946c3f001b6519f87806dc4ac3f15e578f80035795e3e33f15e578f8cfc3655e3e7e1e00014380033655e3ec3f0d9578f8003006d946
noncomputable def c2549trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcfc72bc7d7c3f1caf1f5f0fc4abc7d7000d2af1f5ccfc4abc7d7000dcaf1f5c0030db27d733f036c9f5ccfc00037b77e1f5e571c80030003797c3f0000dedf0fc0db27d7
noncomputable def c2549tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27874909298) c2549trl c2549trr
noncomputable def c2549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27783070990) c2549tl c2549tr
noncomputable def c2549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xe5792af2bcab6551b6401b40018000), (unpackWindows 8 3 5 0xc3f067e1f8880d17e1e033c0030000), c2549t⟩
theorem c2549tll_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549tll.values = true := by
  decide +kernel
theorem c2549tlr_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549tlr.values = true := by
  decide +kernel
theorem c2549tl_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 892279500221) c2549tll c2549tlr (by decide +kernel) c2549tll_closed c2549tlr_closed
theorem c2549trl_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549trl.values = true := by
  decide +kernel
theorem c2549trr_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549trr.values = true := by
  decide +kernel
theorem c2549tr_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27874909298) c2549trl c2549trr (by decide +kernel) c2549trl_closed c2549trr_closed
theorem c2549t_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27783070990) c2549tl c2549tr (by decide +kernel) c2549tl_closed c2549tr_closed
noncomputable def c2549 : VerifiedNonhalting4 := ⟨c2549M,
  GhostNGram.check_neverHalts c2549M c2549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2549t_closed)⟩
noncomputable def c2550M : Machine 4 := unpackMachine4 16663135337
noncomputable def c2550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0fd0f08c0e30300f100c0c30003003d
noncomputable def c2550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2550t⟩
theorem c2550t_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550t.values = true := by
  decide +kernel
noncomputable def c2550 : VerifiedNonhalting4 := ⟨c2550M,
  GhostNGram.check_neverHalts c2550M c2550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2550t_closed)⟩
noncomputable def c2551M : Machine 4 := unpackMachine4 16663135357
noncomputable def c2551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03f43c230380f100c0c30303003d
noncomputable def c2551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2551t⟩
theorem c2551t_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551t.values = true := by
  decide +kernel
noncomputable def c2551 : VerifiedNonhalting4 := ⟨c2551M,
  GhostNGram.check_neverHalts c2551M c2551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2551t_closed)⟩
noncomputable def c2552M : Machine 4 := unpackMachine4 16663135437
noncomputable def c2552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e03ffcfd03f4cfd0f0bc3c03c7c3000c0c3030f003d
noncomputable def c2552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2552t⟩
theorem c2552t_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552t.values = true := by
  decide +kernel
noncomputable def c2552 : VerifiedNonhalting4 := ⟨c2552M,
  GhostNGram.check_neverHalts c2552M c2552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2552t_closed)⟩
noncomputable def c2553M : Machine 4 := unpackMachine4 16663135457
noncomputable def c2553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3df0f7c3133f3cfc03c7cf030f3c3000c0c3033c3c3c
noncomputable def c2553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cce03fcc0efff43c2333bcfd0ff40fd3cf7f3d33f4ffd
noncomputable def c2553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2553tl c2553tr
noncomputable def c2553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2553t⟩
theorem c2553tl_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553tl.values = true := by
  decide +kernel
theorem c2553tr_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553tr.values = true := by
  decide +kernel
theorem c2553t_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2553tl c2553tr (by decide +kernel) c2553tl_closed c2553tr_closed
noncomputable def c2553 : VerifiedNonhalting4 := ⟨c2553M,
  GhostNGram.check_neverHalts c2553M c2553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2553t_closed)⟩
noncomputable def c2554M : Machine 4 := unpackMachine4 16663135537
noncomputable def c2554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc03c40fc33f03fc0fc0ff000c0c3033c0c3c
noncomputable def c2554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccce3f380ff0ff43c200f433d03f4c0e
noncomputable def c2554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2554tl c2554tr
noncomputable def c2554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2554t⟩
theorem c2554tl_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554tl.values = true := by
  decide +kernel
theorem c2554tr_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554tr.values = true := by
  decide +kernel
theorem c2554t_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2554tl c2554tr (by decide +kernel) c2554tl_closed c2554tr_closed
noncomputable def c2554 : VerifiedNonhalting4 := ⟨c2554M,
  GhostNGram.check_neverHalts c2554M c2554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2554t_closed)⟩
noncomputable def c2555M : Machine 4 := unpackMachine4 16663135557
noncomputable def c2555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03f43c230380f100c0c3030f003d
noncomputable def c2555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2555t⟩
theorem c2555t_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555t.values = true := by
  decide +kernel
noncomputable def c2555 : VerifiedNonhalting4 := ⟨c2555M,
  GhostNGram.check_neverHalts c2555M c2555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2555t_closed)⟩
noncomputable def c2556M : Machine 4 := unpackMachine4 16663135597
noncomputable def c2556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03f43c230380f100c0c3030f003d
noncomputable def c2556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2556t⟩
theorem c2556t_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556t.values = true := by
  decide +kernel
noncomputable def c2556 : VerifiedNonhalting4 := ⟨c2556M,
  GhostNGram.check_neverHalts c2556M c2556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2556t_closed)⟩
noncomputable def c2557M : Machine 4 := unpackMachine4 16727143217
noncomputable def c2557tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f10ccc73331003c73031000c300300c0c40331
noncomputable def c2557tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc2cc3080cc20f30b3002300f40c3d330f430c2
noncomputable def c2557tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c2557tll c2557tlr
noncomputable def c2557trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcceccc3800ce3033b300e0cf0b33c20c038330e
noncomputable def c2557trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333fcc0ff033fcc33f3000cc03f00cfc00ff
noncomputable def c2557tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c2557trl c2557trr
noncomputable def c2557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c2557tl c2557tr
noncomputable def c2557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2557t⟩
theorem c2557tll_closed : every (GhostNGram.checkLocal c2557M c2557S 2) c2557tll.values = true := by
  decide +kernel
theorem c2557tlr_closed : every (GhostNGram.checkLocal c2557M c2557S 2) c2557tlr.values = true := by
  decide +kernel
theorem c2557tl_closed : every (GhostNGram.checkLocal c2557M c2557S 2) c2557tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c2557tll c2557tlr (by decide +kernel) c2557tll_closed c2557tlr_closed
theorem c2557trl_closed : every (GhostNGram.checkLocal c2557M c2557S 2) c2557trl.values = true := by
  decide +kernel
theorem c2557trr_closed : every (GhostNGram.checkLocal c2557M c2557S 2) c2557trr.values = true := by
  decide +kernel
theorem c2557tr_closed : every (GhostNGram.checkLocal c2557M c2557S 2) c2557tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c2557trl c2557trr (by decide +kernel) c2557trl_closed c2557trr_closed
theorem c2557t_closed : every (GhostNGram.checkLocal c2557M c2557S 2) c2557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c2557tl c2557tr (by decide +kernel) c2557tl_closed c2557tr_closed
noncomputable def c2557 : VerifiedNonhalting4 := ⟨c2557M,
  GhostNGram.check_neverHalts c2557M c2557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2557t_closed)⟩
noncomputable def c2558M : Machine 4 := unpackMachine4 17367143217
noncomputable def c2558tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c730f1cfcc40f310fcc400f10ccc4f03100cc43031000c33030cc0c73331
noncomputable def c2558tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330c20330b300230cf4c0fd0c3080c3d330f4c03dcf3c4003dcc0f4033d
noncomputable def c2558tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c2558tll c2558tlr
noncomputable def c2558trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33b30ce003383f0ecfc38c0ce0cc38300ecc03833c2cf30803c2ccf0b330e
noncomputable def c2558trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcff333fc00ff03cfccf3f303fcc03f00cfcc3ce3333803ce300ccc33f
noncomputable def c2558tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c2558trl c2558trr
noncomputable def c2558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c2558tl c2558tr
noncomputable def c2558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2558t⟩
theorem c2558tll_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tll.values = true := by
  decide +kernel
theorem c2558tlr_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tlr.values = true := by
  decide +kernel
theorem c2558tl_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c2558tll c2558tlr (by decide +kernel) c2558tll_closed c2558tlr_closed
theorem c2558trl_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558trl.values = true := by
  decide +kernel
theorem c2558trr_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558trr.values = true := by
  decide +kernel
theorem c2558tr_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c2558trl c2558trr (by decide +kernel) c2558trl_closed c2558trr_closed
theorem c2558t_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c2558tl c2558tr (by decide +kernel) c2558tl_closed c2558tr_closed
noncomputable def c2558 : VerifiedNonhalting4 := ⟨c2558M,
  GhostNGram.check_neverHalts c2558M c2558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2558t_closed)⟩
noncomputable def c2559M : Machine 4 := unpackMachine4 16727151217
noncomputable def c2559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcc0ecf08fc2c00f03d300b0f100c00f100f43c2
noncomputable def c2559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2559t⟩
theorem c2559t_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559t.values = true := by
  decide +kernel
noncomputable def c2559 : VerifiedNonhalting4 := ⟨c2559M,
  GhostNGram.check_neverHalts c2559M c2559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2559t_closed)⟩
noncomputable def c2560M : Machine 4 := unpackMachine4 17367151217
noncomputable def c2560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03303fcfc20f0b3c2303b0fdc0f40fdc3c403030c00f100f4c02
noncomputable def c2560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2560t⟩
theorem c2560t_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560t.values = true := by
  decide +kernel
noncomputable def c2560 : VerifiedNonhalting4 := ⟨c2560M,
  GhostNGram.check_neverHalts c2560M c2560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2560t_closed)⟩
noncomputable def c2561M : Machine 4 := unpackMachine4 16727159217
noncomputable def c2561tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x17058eac7c10196c7e1f060b80008bad000c0022eb4cb80008bad01963ab1f040000eac7990000c7e1e66179000018000000000600d7900001800000000ca0400061f8799
noncomputable def c2561tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x32e1563f0ba0b8558fc2e01960001039705800040e000d563f0b800000653020001563cc0806b8003ac9019787e1f05705e1f87c15c2e000eb240003f0f302
noncomputable def c2561tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1582076757953) c2561tll c2561tlr
noncomputable def c2561trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5c16fc3e18800300035970197563e189705d58f8620196fc3e188003007565e32e001d5978065807583232e0fc3f0ba0b83f0fc2e5c1601d60ca0b8007565e
noncomputable def c2561trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x32e0000d75e0b800035d7000d87e16fccb861f85bf82e187e16fc00331f85bf32e0c7e16fccb80eac5bf5c2e000248c0030eac5bf82e03ab16fe0b831f85bf
noncomputable def c2561tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28856813859) c2561trl c2561trr
noncomputable def c2561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 871431214) c2561tl c2561tr
noncomputable def c2561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xc3f0c7e003abf0fab1e3ab00018000), (unpackWindows 8 3 5 0x5c2e035e0b819705c16032c0030000), c2561t⟩
theorem c2561tll_closed : every (GhostNGram.checkLocal c2561M c2561S 2) c2561tll.values = true := by
  decide +kernel
theorem c2561tlr_closed : every (GhostNGram.checkLocal c2561M c2561S 2) c2561tlr.values = true := by
  decide +kernel
theorem c2561tl_closed : every (GhostNGram.checkLocal c2561M c2561S 2) c2561tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1582076757953) c2561tll c2561tlr (by decide +kernel) c2561tll_closed c2561tlr_closed
theorem c2561trl_closed : every (GhostNGram.checkLocal c2561M c2561S 2) c2561trl.values = true := by
  decide +kernel
theorem c2561trr_closed : every (GhostNGram.checkLocal c2561M c2561S 2) c2561trr.values = true := by
  decide +kernel
theorem c2561tr_closed : every (GhostNGram.checkLocal c2561M c2561S 2) c2561tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28856813859) c2561trl c2561trr (by decide +kernel) c2561trl_closed c2561trr_closed
theorem c2561t_closed : every (GhostNGram.checkLocal c2561M c2561S 2) c2561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 871431214) c2561tl c2561tr (by decide +kernel) c2561tl_closed c2561tr_closed
noncomputable def c2561 : VerifiedNonhalting4 := ⟨c2561M,
  GhostNGram.check_neverHalts c2561M c2561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2561t_closed)⟩
noncomputable def c2562M : Machine 4 := unpackMachine4 17367159217
noncomputable def c2562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f703d03f70fd03c70f100c0c30f0c003d
noncomputable def c2562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcc3330ffc3fff08c0e0f0b3c23f0b033
noncomputable def c2562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2562tl c2562tr
noncomputable def c2562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2562t⟩
theorem c2562tl_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562tl.values = true := by
  decide +kernel
theorem c2562tr_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562tr.values = true := by
  decide +kernel
theorem c2562t_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2562tl c2562tr (by decide +kernel) c2562tl_closed c2562tr_closed
noncomputable def c2562 : VerifiedNonhalting4 := ⟨c2562M,
  GhostNGram.check_neverHalts c2562M c2562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2562t_closed)⟩
noncomputable def c2563M : Machine 4 := unpackMachine4 16663175217
noncomputable def c2563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffccce3038f0e3f3803d0cf40f100c00f00fc43c2
noncomputable def c2563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2563t⟩
theorem c2563t_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563t.values = true := by
  decide +kernel
noncomputable def c2563 : VerifiedNonhalting4 := ⟨c2563M,
  GhostNGram.check_neverHalts c2563M c2563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2563t_closed)⟩
noncomputable def c2564M : Machine 4 := unpackMachine4 16663183217
noncomputable def c2564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30380ff00f403003c43c2
noncomputable def c2564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2564t⟩
theorem c2564t_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564t.values = true := by
  decide +kernel
noncomputable def c2564 : VerifiedNonhalting4 := ⟨c2564M,
  GhostNGram.check_neverHalts c2564M c2564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2564t_closed)⟩
noncomputable def c2565M : Machine 4 := unpackMachine4 16727191217
noncomputable def c2565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc230080c2c30803d00c00f1c3c703d
noncomputable def c2565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03ff003cf08fc2303803f
noncomputable def c2565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2565tl c2565tr
noncomputable def c2565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2565t⟩
theorem c2565tl_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565tl.values = true := by
  decide +kernel
theorem c2565tr_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565tr.values = true := by
  decide +kernel
theorem c2565t_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2565tl c2565tr (by decide +kernel) c2565tl_closed c2565tr_closed
noncomputable def c2565 : VerifiedNonhalting4 := ⟨c2565M,
  GhostNGram.check_neverHalts c2565M c2565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2565t_closed)⟩
noncomputable def c2566M : Machine 4 := unpackMachine4 17367191217
noncomputable def c2566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3080fdc3f4c02c3c403d00c0c3003c703d
noncomputable def c2566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ff3f08c0e33083c2cf0b033
noncomputable def c2566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2566tl c2566tr
noncomputable def c2566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2566t⟩
theorem c2566tl_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566tl.values = true := by
  decide +kernel
theorem c2566tr_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566tr.values = true := by
  decide +kernel
theorem c2566t_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2566tl c2566tr (by decide +kernel) c2566tl_closed c2566tr_closed
noncomputable def c2566 : VerifiedNonhalting4 := ⟨c2566M,
  GhostNGram.check_neverHalts c2566M c2566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2566t_closed)⟩
noncomputable def c2567M : Machine 4 := unpackMachine4 17047199217
noncomputable def c2567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3038f0e030c03d00c033003c43c2
noncomputable def c2567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2567t⟩
theorem c2567t_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567t.values = true := by
  decide +kernel
noncomputable def c2567 : VerifiedNonhalting4 := ⟨c2567M,
  GhostNGram.check_neverHalts c2567M c2567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2567t_closed)⟩
noncomputable def c2568M : Machine 4 := unpackMachine4 17687199217
noncomputable def c2568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff3f38f0e33380f30f0803d0cf40f100c03f00fc4c0e
noncomputable def c2568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2568t⟩
theorem c2568t_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568t.values = true := by
  decide +kernel
noncomputable def c2568 : VerifiedNonhalting4 := ⟨c2568M,
  GhostNGram.check_neverHalts c2568M c2568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2568t_closed)⟩
noncomputable def c2569M : Machine 4 := unpackMachine4 16730247217
noncomputable def c2569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0e000c3c200c00f1000800e
noncomputable def c2569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2569t⟩
theorem c2569t_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569t.values = true := by
  decide +kernel
noncomputable def c2569 : VerifiedNonhalting4 := ⟨c2569M,
  GhostNGram.check_neverHalts c2569M c2569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2569t_closed)⟩
noncomputable def c2570M : Machine 4 := unpackMachine4 16794247217
noncomputable def c2570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08c02030b0c2c3c400200c003103c7002
noncomputable def c2570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc00c03f03fcc0e3f0800ec038003
noncomputable def c2570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2570tl c2570tr
noncomputable def c2570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2570t⟩
theorem c2570tl_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570tl.values = true := by
  decide +kernel
theorem c2570tr_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570tr.values = true := by
  decide +kernel
theorem c2570t_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2570tl c2570tr (by decide +kernel) c2570tl_closed c2570tr_closed
noncomputable def c2570 : VerifiedNonhalting4 := ⟨c2570M,
  GhostNGram.check_neverHalts c2570M c2570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2570t_closed)⟩
noncomputable def c2571M : Machine 4 := unpackMachine4 17050247217
noncomputable def c2571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0e000c3c200c00f1000800e
noncomputable def c2571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2571t⟩
theorem c2571t_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571t.values = true := by
  decide +kernel
noncomputable def c2571 : VerifiedNonhalting4 := ⟨c2571M,
  GhostNGram.check_neverHalts c2571M c2571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2571t_closed)⟩
noncomputable def c2572M : Machine 4 := unpackMachine4 17370263217
noncomputable def c2572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30080c2c334002c00b0f1003403100c0c3003c40cd
noncomputable def c2572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc033c0cc03f003b00e0f0b3c23f08c0e
noncomputable def c2572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2572tl c2572tr
noncomputable def c2572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2572t⟩
theorem c2572tl_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572tl.values = true := by
  decide +kernel
theorem c2572tr_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572tr.values = true := by
  decide +kernel
theorem c2572t_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2572tl c2572tr (by decide +kernel) c2572tl_closed c2572tr_closed
noncomputable def c2572 : VerifiedNonhalting4 := ⟨c2572M,
  GhostNGram.check_neverHalts c2572M c2572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2572t_closed)⟩
noncomputable def c2573M : Machine 4 := unpackMachine4 17370271217
noncomputable def c2573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc00e3038033033400200c0c3003c43c2
noncomputable def c2573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2573t⟩
theorem c2573t_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573t.values = true := by
  decide +kernel
noncomputable def c2573 : VerifiedNonhalting4 := ⟨c2573M,
  GhostNGram.check_neverHalts c2573M c2573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2573t_closed)⟩
noncomputable def c2574M : Machine 4 := unpackMachine4 17370279217
noncomputable def c2574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08002c008c02c3c40cd00c0c3003c70cd
noncomputable def c2574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0cc03f03fcc0e3f0800ec038033
noncomputable def c2574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2574tl c2574tr
noncomputable def c2574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2574t⟩
theorem c2574tl_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574tl.values = true := by
  decide +kernel
theorem c2574tr_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574tr.values = true := by
  decide +kernel
theorem c2574t_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2574tl c2574tr (by decide +kernel) c2574tl_closed c2574tr_closed
noncomputable def c2574 : VerifiedNonhalting4 := ⟨c2574M,
  GhostNGram.check_neverHalts c2574M c2574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2574t_closed)⟩
noncomputable def c2575M : Machine 4 := unpackMachine4 17370295217
noncomputable def c2575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x80f103343cd3cc0cf000c0c300cc0ff0
noncomputable def c2575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0330ccc0ff3c38cce0038c0e0c38fce
noncomputable def c2575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2575tl c2575tr
noncomputable def c2575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2575t⟩
theorem c2575tl_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575tl.values = true := by
  decide +kernel
theorem c2575tr_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575tr.values = true := by
  decide +kernel
theorem c2575t_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2575tl c2575tr (by decide +kernel) c2575tl_closed c2575tr_closed
noncomputable def c2575 : VerifiedNonhalting4 := ⟨c2575M,
  GhostNGram.check_neverHalts c2575M c2575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2575t_closed)⟩
noncomputable def c2576M : Machine 4 := unpackMachine4 17370319217
noncomputable def c2576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf080cd0f3400233c0ff000c0c303cc00f1
noncomputable def c2576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00cc33303fccce303830e3c38fce
noncomputable def c2576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2576tl c2576tr
noncomputable def c2576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2576t⟩
theorem c2576tl_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576tl.values = true := by
  decide +kernel
theorem c2576tr_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576tr.values = true := by
  decide +kernel
theorem c2576t_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2576tl c2576tr (by decide +kernel) c2576tl_closed c2576tr_closed
noncomputable def c2576 : VerifiedNonhalting4 := ⟨c2576M,
  GhostNGram.check_neverHalts c2576M c2576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2576t_closed)⟩
noncomputable def c2577M : Machine 4 := unpackMachine4 17370343217
noncomputable def c2577tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c4cf000c0c303cc0ff0
noncomputable def c2577tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f7f3d30f7c3d3cf40fd
noncomputable def c2577tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2577tll c2577tlr
noncomputable def c2577trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3bc0e0c3800efff40020f08c0e
noncomputable def c2577trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33303fffce333bcce3f38033
noncomputable def c2577tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c2577trl c2577trr
noncomputable def c2577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2577tl c2577tr
noncomputable def c2577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2577t⟩
theorem c2577tll_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577tll.values = true := by
  decide +kernel
theorem c2577tlr_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577tlr.values = true := by
  decide +kernel
theorem c2577tl_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2577tll c2577tlr (by decide +kernel) c2577tll_closed c2577tlr_closed
theorem c2577trl_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577trl.values = true := by
  decide +kernel
theorem c2577trr_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577trr.values = true := by
  decide +kernel
theorem c2577tr_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c2577trl c2577trr (by decide +kernel) c2577trl_closed c2577trr_closed
theorem c2577t_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2577tl c2577tr (by decide +kernel) c2577tl_closed c2577tr_closed
noncomputable def c2577 : VerifiedNonhalting4 := ⟨c2577M,
  GhostNGram.check_neverHalts c2577M c2577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2577t_closed)⟩
noncomputable def c2578M : Machine 4 := unpackMachine4 17370351217
noncomputable def c2578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc00e303803303f400200c0c3003c43c2
noncomputable def c2578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2578t⟩
theorem c2578t_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578t.values = true := by
  decide +kernel
noncomputable def c2578 : VerifiedNonhalting4 := ⟨c2578M,
  GhostNGram.check_neverHalts c2578M c2578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2578t_closed)⟩
noncomputable def c2579M : Machine 4 := unpackMachine4 17370359217
noncomputable def c2579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020f08002c008c02c3c40fd00c0c3003c70fd
noncomputable def c2579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03330fc0ffc038c0e3f0bfc20038033
noncomputable def c2579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2579tl c2579tr
noncomputable def c2579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2579t⟩
theorem c2579tl_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tl.values = true := by
  decide +kernel
theorem c2579tr_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tr.values = true := by
  decide +kernel
theorem c2579t_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2579tl c2579tr (by decide +kernel) c2579tl_closed c2579tr_closed
noncomputable def c2579 : VerifiedNonhalting4 := ⟨c2579M,
  GhostNGram.check_neverHalts c2579M c2579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2579t_closed)⟩
noncomputable def c2580M : Machine 4 := unpackMachine4 17370375217
noncomputable def c2580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd00080f10fc40fd33c03f000c0c303cc0ff0
noncomputable def c2580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0330ccc0ff3c38cce0038c0e0c38fce
noncomputable def c2580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2580tl c2580tr
noncomputable def c2580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2580t⟩
theorem c2580tl_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580tl.values = true := by
  decide +kernel
theorem c2580tr_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580tr.values = true := by
  decide +kernel
theorem c2580t_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2580tl c2580tr (by decide +kernel) c2580tl_closed c2580tr_closed
noncomputable def c2580 : VerifiedNonhalting4 := ⟨c2580M,
  GhostNGram.check_neverHalts c2580M c2580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2580t_closed)⟩
noncomputable def c2581M : Machine 4 := unpackMachine4 17370383217
noncomputable def c2581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x83f103f43fd33c0ff000c0c303cc00f1
noncomputable def c2581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0330ccc0ff3c38cce0038c0e0c38fce
noncomputable def c2581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2581tl c2581tr
noncomputable def c2581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2581t⟩
theorem c2581tl_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581tl.values = true := by
  decide +kernel
theorem c2581tr_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581tr.values = true := by
  decide +kernel
theorem c2581t_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2581tl c2581tr (by decide +kernel) c2581tl_closed c2581tr_closed
noncomputable def c2581 : VerifiedNonhalting4 := ⟨c2581M,
  GhostNGram.check_neverHalts c2581M c2581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2581t_closed)⟩
noncomputable def c2582M : Machine 4 := unpackMachine4 17370391217
noncomputable def c2582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc00e303803303f400200c0c3003c43c2
noncomputable def c2582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2582t⟩
theorem c2582t_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582t.values = true := by
  decide +kernel
noncomputable def c2582 : VerifiedNonhalting4 := ⟨c2582M,
  GhostNGram.check_neverHalts c2582M c2582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2582t_closed)⟩
noncomputable def c2583M : Machine 4 := unpackMachine4 17690247217
noncomputable def c2583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc33303fcfce3c38cce00ccc0e0f0800e0fc403003c00f1000830e
noncomputable def c2583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2583t⟩
theorem c2583t_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583t.values = true := by
  decide +kernel
noncomputable def c2583 : VerifiedNonhalting4 := ⟨c2583M,
  GhostNGram.check_neverHalts c2583M c2583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2583t_closed)⟩
noncomputable def c2584M : Machine 4 := unpackMachine4 16733447217
noncomputable def c2584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03f303b003c0fc3c2cf0b0f100c00f13008fc2
noncomputable def c2584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2584t⟩
theorem c2584t_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584t.values = true := by
  decide +kernel
noncomputable def c2584 : VerifiedNonhalting4 := ⟨c2584M,
  GhostNGram.check_neverHalts c2584M c2584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2584t_closed)⟩
noncomputable def c2585M : Machine 4 := unpackMachine4 16797447217
noncomputable def c2585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03f03ff0033f08c0e00fc3c2030b0c2c3c403000c40f1300b3c2
noncomputable def c2585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2585t⟩
theorem c2585t_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585t.values = true := by
  decide +kernel
noncomputable def c2585 : VerifiedNonhalting4 := ⟨c2585M,
  GhostNGram.check_neverHalts c2585M c2585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2585t_closed)⟩
noncomputable def c2586M : Machine 4 := unpackMachine4 17053463217
noncomputable def c2586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03fcc0e03083c2c00c00d033403100c0c3003c4c02
noncomputable def c2586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2586t⟩
theorem c2586t_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586t.values = true := by
  decide +kernel
noncomputable def c2586 : VerifiedNonhalting4 := ⟨c2586M,
  GhostNGram.check_neverHalts c2586M c2586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2586t_closed)⟩
noncomputable def c2587M : Machine 4 := unpackMachine4 17053471217
noncomputable def c2587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff3038003c00cc020f080f100c0c30033400e
noncomputable def c2587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2587t⟩
theorem c2587t_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587t.values = true := by
  decide +kernel
noncomputable def c2587 : VerifiedNonhalting4 := ⟨c2587M,
  GhostNGram.check_neverHalts c2587M c2587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2587t_closed)⟩
noncomputable def c2588M : Machine 4 := unpackMachine4 17053479217
noncomputable def c2588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0ec00c03f0334c0200c0c3003c43c2
noncomputable def c2588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2588t⟩
theorem c2588t_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588t.values = true := by
  decide +kernel
noncomputable def c2588 : VerifiedNonhalting4 := ⟨c2588M,
  GhostNGram.check_neverHalts c2588M c2588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2588t_closed)⟩
noncomputable def c2589M : Machine 4 := unpackMachine4 17053495217
noncomputable def c2589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff0c300ff0033038f0ecc0cf020334c023cc003030c033003c43c2
noncomputable def c2589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2589t⟩
theorem c2589t_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589t.values = true := by
  decide +kernel
noncomputable def c2589 : VerifiedNonhalting4 := ⟨c2589M,
  GhostNGram.check_neverHalts c2589M c2589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2589t_closed)⟩
noncomputable def c2590M : Machine 4 := unpackMachine4 17053503217
noncomputable def c2590tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x22793815190063d000021380d400000000000c50100000056258314040000000213815190001a581589e4d8063d0340000213700000000000000c000000020562583000001a50000084d8063d035381569370
noncomputable def c2590tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x18f815896283800000084e054602000000793815180800063c000000a0e000006562793825400000000031460200018f0084e0550400063d5693815410000060002138254000002258314602
noncomputable def c2590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 7023819154055221) c2590tll c2590tlr
noncomputable def c2590trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x60000033c5c00063d589e4d082006958000000200cf40d7000000080300000669381588f863d035381589c7a0001a500000060a800069605625982a00000621381588f800063c00084d082
noncomputable def c2590trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x3d035c6938156a2c00001a279380f570069584e0562796cf40d7084e055a8b0063d0000008353c018f42056278d4f0000004e0562586c00001800002a53f00000656258a94fc000018021380f57
noncomputable def c2590tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1741766577943) c2590trl c2590trr
noncomputable def c2590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 449519111219715106) c2590tl c2590tr
noncomputable def c2590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 4 6 0x4e056289e4e055a4e00084e081589e4e055a815896693815213815562793815693000213000008562583000003000000), (unpackWindows 6 4 6 0x1a50063d000018f18f40d000006000000), c2590t⟩
theorem c2590tll_closed : every (GhostNGram.checkLocal c2590M c2590S 3) c2590tll.values = true := by
  decide +kernel
theorem c2590tlr_closed : every (GhostNGram.checkLocal c2590M c2590S 3) c2590tlr.values = true := by
  decide +kernel
theorem c2590tl_closed : every (GhostNGram.checkLocal c2590M c2590S 3) c2590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 7023819154055221) c2590tll c2590tlr (by decide +kernel) c2590tll_closed c2590tlr_closed
theorem c2590trl_closed : every (GhostNGram.checkLocal c2590M c2590S 3) c2590trl.values = true := by
  decide +kernel
theorem c2590trr_closed : every (GhostNGram.checkLocal c2590M c2590S 3) c2590trr.values = true := by
  decide +kernel
theorem c2590tr_closed : every (GhostNGram.checkLocal c2590M c2590S 3) c2590tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1741766577943) c2590trl c2590trr (by decide +kernel) c2590trl_closed c2590trr_closed
theorem c2590t_closed : every (GhostNGram.checkLocal c2590M c2590S 3) c2590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 449519111219715106) c2590tl c2590tr (by decide +kernel) c2590tl_closed c2590tr_closed
noncomputable def c2590 : VerifiedNonhalting4 := ⟨c2590M,
  GhostNGram.check_neverHalts c2590M c2590S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2590t_closed)⟩
noncomputable def c2591M : Machine 4 := unpackMachine4 17053511217
noncomputable def c2591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf020334c020c08f3000c0c300cc00f1
noncomputable def c2591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff0c300ff3033038f0ec00c0c3
noncomputable def c2591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2591tl c2591tr
noncomputable def c2591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2591t⟩
theorem c2591tl_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591tl.values = true := by
  decide +kernel
theorem c2591tr_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591tr.values = true := by
  decide +kernel
theorem c2591t_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2591tl c2591tr (by decide +kernel) c2591tl_closed c2591tr_closed
noncomputable def c2591 : VerifiedNonhalting4 := ⟨c2591M,
  GhostNGram.check_neverHalts c2591M c2591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2591t_closed)⟩
noncomputable def c2592M : Machine 4 := unpackMachine4 17053519217
noncomputable def c2592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff0c300fc3033c3b003cc0c3c23008f0203c403030c0f300334c0e
noncomputable def c2592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2592t⟩
theorem c2592t_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592t.values = true := by
  decide +kernel
noncomputable def c2592 : VerifiedNonhalting4 := ⟨c2592M,
  GhostNGram.check_neverHalts c2592M c2592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2592t_closed)⟩
noncomputable def c2593M : Machine 4 := unpackMachine4 17053543217
noncomputable def c2593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc20f080fdc3f4c0203c70f100c0c30f0c4c3d
noncomputable def c2593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc33fccfc0ffc00c03f3f08c0e333b03f
noncomputable def c2593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2593tl c2593tr
noncomputable def c2593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2593t⟩
theorem c2593tl_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593tl.values = true := by
  decide +kernel
theorem c2593tr_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593tr.values = true := by
  decide +kernel
theorem c2593t_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2593tl c2593tr (by decide +kernel) c2593tl_closed c2593tr_closed
noncomputable def c2593 : VerifiedNonhalting4 := ⟨c2593M,
  GhostNGram.check_neverHalts c2593M c2593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2593t_closed)⟩
noncomputable def c2594M : Machine 4 := unpackMachine4 17053551217
noncomputable def c2594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0ec00c03f03f4c0200c0c3003c43c2
noncomputable def c2594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2594t⟩
theorem c2594t_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594t.values = true := by
  decide +kernel
noncomputable def c2594 : VerifiedNonhalting4 := ⟨c2594M,
  GhostNGram.check_neverHalts c2594M c2594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2594t_closed)⟩
noncomputable def c2595M : Machine 4 := unpackMachine4 17053559217
noncomputable def c2595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3ff0ff0030f08c0e00fcc0233f7cfd03c403030c3c3003f7c02
noncomputable def c2595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2595t⟩
theorem c2595t_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595t.values = true := by
  decide +kernel
noncomputable def c2595 : VerifiedNonhalting4 := ⟨c2595M,
  GhostNGram.check_neverHalts c2595M c2595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2595t_closed)⟩
noncomputable def c2596M : Machine 4 := unpackMachine4 17053575217
noncomputable def c2596tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103fc40ff00ffc33ff000fc033f0000c03030cc0c333f0
noncomputable def c2596tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333c203f0b30c200f0833c20c00b3002303f40ffd33ff430c2
noncomputable def c2596tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c2596tll c2596tlr
noncomputable def c2596trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc003000ff33ce0ff3b3fce0c33b30cecff08300ecc03833ce
noncomputable def c2596trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffc03ff30ffc0fff33cfc00ff00cfcc33f03cfcc0ff
noncomputable def c2596tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49215) c2596trl c2596trr
noncomputable def c2596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c2596tl c2596tr
noncomputable def c2596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2596t⟩
theorem c2596tll_closed : every (GhostNGram.checkLocal c2596M c2596S 2) c2596tll.values = true := by
  decide +kernel
theorem c2596tlr_closed : every (GhostNGram.checkLocal c2596M c2596S 2) c2596tlr.values = true := by
  decide +kernel
theorem c2596tl_closed : every (GhostNGram.checkLocal c2596M c2596S 2) c2596tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c2596tll c2596tlr (by decide +kernel) c2596tll_closed c2596tlr_closed
theorem c2596trl_closed : every (GhostNGram.checkLocal c2596M c2596S 2) c2596trl.values = true := by
  decide +kernel
theorem c2596trr_closed : every (GhostNGram.checkLocal c2596M c2596S 2) c2596trr.values = true := by
  decide +kernel
theorem c2596tr_closed : every (GhostNGram.checkLocal c2596M c2596S 2) c2596tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49215) c2596trl c2596trr (by decide +kernel) c2596trl_closed c2596trr_closed
theorem c2596t_closed : every (GhostNGram.checkLocal c2596M c2596S 2) c2596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c2596tl c2596tr (by decide +kernel) c2596tl_closed c2596tr_closed
noncomputable def c2596 : VerifiedNonhalting4 := ⟨c2596M,
  GhostNGram.check_neverHalts c2596M c2596S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2596t_closed)⟩
noncomputable def c2597M : Machine 4 := unpackMachine4 17053583217
noncomputable def c2597tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x695800021384d401a562155a4e135000000562583140400000002138551900000089e4e154646958340000213701a560d4e155a4dc00006940000213600000000000000c000000021562583000001a585589e4d8000000000000c501
noncomputable def c2597tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x695834000001c220001a500000060a8000001e4e15460200018f000000283800063e156258a0e0000000000c518080000022583146020001a555a4e1558400001800084e195000006562793865400000084e154602
noncomputable def c2597tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 115724156163425) c2597tll c2597tlr
noncomputable def c2597trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x1800000cf170000065625833c5c000019a4e156296006958000000200e560d7000000080300018f000213421800063d589e4d0860001a50002136108000695589e4d8421a560d4e156271e800001884e156296
noncomputable def c2597trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x2560d7084e155a8b95835c6938556a2c000018021384f5700000689e4e13d5c01a561385589e5b00000689e4d094fc01a560000020d4f00000600000a94fc00001958962a53f0000060084d094fc01a562156278d4f
noncomputable def c2597tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 83841553947) c2597trl c2597trr
noncomputable def c2597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 115866778048554) c2597tl c2597tr
noncomputable def c2597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 4 6 0x4e156289e4e155a4e10084e185589e4e155a855896693855213855562793855693000213000008562583000003000000), (unpackWindows 5 4 6 0x1a50069581a560d000006000000), c2597t⟩
theorem c2597tll_closed : every (GhostNGram.checkLocal c2597M c2597S 3) c2597tll.values = true := by
  decide +kernel
theorem c2597tlr_closed : every (GhostNGram.checkLocal c2597M c2597S 3) c2597tlr.values = true := by
  decide +kernel
theorem c2597tl_closed : every (GhostNGram.checkLocal c2597M c2597S 3) c2597tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 115724156163425) c2597tll c2597tlr (by decide +kernel) c2597tll_closed c2597tlr_closed
theorem c2597trl_closed : every (GhostNGram.checkLocal c2597M c2597S 3) c2597trl.values = true := by
  decide +kernel
theorem c2597trr_closed : every (GhostNGram.checkLocal c2597M c2597S 3) c2597trr.values = true := by
  decide +kernel
theorem c2597tr_closed : every (GhostNGram.checkLocal c2597M c2597S 3) c2597tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 83841553947) c2597trl c2597trr (by decide +kernel) c2597trl_closed c2597trr_closed
theorem c2597t_closed : every (GhostNGram.checkLocal c2597M c2597S 3) c2597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 115866778048554) c2597tl c2597tr (by decide +kernel) c2597tl_closed c2597tr_closed
noncomputable def c2597 : VerifiedNonhalting4 := ⟨c2597M,
  GhostNGram.check_neverHalts c2597M c2597S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2597t_closed)⟩
noncomputable def c2598M : Machine 4 := unpackMachine4 17053591217
noncomputable def c2598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0ec00c03f03f4c0200c0c3003c43c2
noncomputable def c2598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2598t⟩
theorem c2598t_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598t.values = true := by
  decide +kernel
noncomputable def c2598 : VerifiedNonhalting4 := ⟨c2598M,
  GhostNGram.check_neverHalts c2598M c2598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2598t_closed)⟩
noncomputable def c2599M : Machine 4 := unpackMachine4 17053599217
noncomputable def c2599tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0800fd033f430020fcc000f1000c0303003cc00cf1
noncomputable def c2599tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff000fc0c3f003fc03c30c0383f0e3000cc3c3
noncomputable def c2599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c2599tl c2599tr
noncomputable def c2599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c2599t⟩
theorem c2599tl_closed : every (GhostNGram.checkLocal c2599M c2599S 2) c2599tl.values = true := by
  decide +kernel
theorem c2599tr_closed : every (GhostNGram.checkLocal c2599M c2599S 2) c2599tr.values = true := by
  decide +kernel
theorem c2599t_closed : every (GhostNGram.checkLocal c2599M c2599S 2) c2599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c2599tl c2599tr (by decide +kernel) c2599tl_closed c2599tr_closed
noncomputable def c2599 : VerifiedNonhalting4 := ⟨c2599M,
  GhostNGram.check_neverHalts c2599M c2599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2599t_closed)⟩
noncomputable def c2600M : Machine 4 := unpackMachine4 17117447217
noncomputable def c2600tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300e0f03800c20f008330200f083331003c40c31000c030310f0c43002
noncomputable def c2600tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc0cff3330c003f030fc030330c0cc003003380cce3300cc0c3
noncomputable def c2600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c2600tl c2600tr
noncomputable def c2600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c2600t⟩
theorem c2600tl_closed : every (GhostNGram.checkLocal c2600M c2600S 2) c2600tl.values = true := by
  decide +kernel
theorem c2600tr_closed : every (GhostNGram.checkLocal c2600M c2600S 2) c2600tr.values = true := by
  decide +kernel
theorem c2600t_closed : every (GhostNGram.checkLocal c2600M c2600S 2) c2600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c2600tl c2600tr (by decide +kernel) c2600tl_closed c2600tr_closed
noncomputable def c2600 : VerifiedNonhalting4 := ⟨c2600M,
  GhostNGram.check_neverHalts c2600M c2600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2600t_closed)⟩
noncomputable def c2601M : Machine 4 := unpackMachine4 17373463217
noncomputable def c2601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3080cdc334c0203c70f100c0c3000c400d
noncomputable def c2601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00ff03f03fcc0e0f0b3c23f0b033
noncomputable def c2601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2601tl c2601tr
noncomputable def c2601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2601t⟩
theorem c2601tl_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601tl.values = true := by
  decide +kernel
theorem c2601tr_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601tr.values = true := by
  decide +kernel
theorem c2601t_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2601tl c2601tr (by decide +kernel) c2601tl_closed c2601tr_closed
noncomputable def c2601 : VerifiedNonhalting4 := ⟨c2601M,
  GhostNGram.check_neverHalts c2601M c2601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2601t_closed)⟩
noncomputable def c2602M : Machine 4 := unpackMachine4 17373471217
noncomputable def c2602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2c334c020f0b0f100c0c3003c40cd
noncomputable def c2602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03ff0330038c0e00cc03f
noncomputable def c2602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2602tl c2602tr
noncomputable def c2602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2602t⟩
theorem c2602tl_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602tl.values = true := by
  decide +kernel
theorem c2602tr_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602tr.values = true := by
  decide +kernel
theorem c2602t_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2602tl c2602tr (by decide +kernel) c2602tl_closed c2602tr_closed
noncomputable def c2602 : VerifiedNonhalting4 := ⟨c2602M,
  GhostNGram.check_neverHalts c2602M c2602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2602t_closed)⟩
noncomputable def c2603M : Machine 4 := unpackMachine4 17373479217
noncomputable def c2603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03f03ff0333f08c0e00fc3c2c334c02c3c403030c00f103373c2
noncomputable def c2603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2603t⟩
theorem c2603t_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603t.values = true := by
  decide +kernel
noncomputable def c2603 : VerifiedNonhalting4 := ⟨c2603M,
  GhostNGram.check_neverHalts c2603M c2603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2603t_closed)⟩
noncomputable def c2604M : Machine 4 := unpackMachine4 17373519217
noncomputable def c2604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf08c02330b3cdc3343cd3f370f1ffc00f1f3c003030c0cf03fc00cd
noncomputable def c2604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff33fc0fc33f03fcf330ccf3333f38fc23038ccec0cc03f
noncomputable def c2604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2604tl c2604tr
noncomputable def c2604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2604t⟩
theorem c2604tl_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604tl.values = true := by
  decide +kernel
theorem c2604tr_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604tr.values = true := by
  decide +kernel
theorem c2604t_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2604tl c2604tr (by decide +kernel) c2604tl_closed c2604tr_closed
noncomputable def c2604 : VerifiedNonhalting4 := ⟨c2604M,
  GhostNGram.check_neverHalts c2604M c2604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2604t_closed)⟩
noncomputable def c2605M : Machine 4 := unpackMachine4 17373543217
noncomputable def c2605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc20f080fdc3f4c0203c70f100c0c30f0c4c3d
noncomputable def c2605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc33fccfc0ffc0cc03f3f08c0e333b03f
noncomputable def c2605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2605tl c2605tr
noncomputable def c2605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2605t⟩
theorem c2605tl_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605tl.values = true := by
  decide +kernel
theorem c2605tr_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605tr.values = true := by
  decide +kernel
theorem c2605t_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2605tl c2605tr (by decide +kernel) c2605tl_closed c2605tr_closed
noncomputable def c2605 : VerifiedNonhalting4 := ⟨c2605M,
  GhostNGram.check_neverHalts c2605M c2605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2605t_closed)⟩
noncomputable def c2606M : Machine 4 := unpackMachine4 17373551217
noncomputable def c2606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03f03ff0333f08c0e00fc3c2c3f4c02c3c403030c00f103f73c2
noncomputable def c2606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2606t⟩
theorem c2606t_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606t.values = true := by
  decide +kernel
noncomputable def c2606 : VerifiedNonhalting4 := ⟨c2606M,
  GhostNGram.check_neverHalts c2606M c2606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2606t_closed)⟩
noncomputable def c2607M : Machine 4 := unpackMachine4 17373559217
noncomputable def c2607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2c3f4c02f00b0f100c0c3003c40fd
noncomputable def c2607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0fcc3f03ff0333f0bfc2303803f
noncomputable def c2607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2607tl c2607tr
noncomputable def c2607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2607t⟩
theorem c2607tl_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607tl.values = true := by
  decide +kernel
theorem c2607tr_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607tr.values = true := by
  decide +kernel
theorem c2607t_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2607tl c2607tr (by decide +kernel) c2607tl_closed c2607tr_closed
noncomputable def c2607 : VerifiedNonhalting4 := ⟨c2607M,
  GhostNGram.check_neverHalts c2607M c2607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2607t_closed)⟩
noncomputable def c2608M : Machine 4 := unpackMachine4 17373575217
noncomputable def c2608tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f73ff0003c40ff1ccfc00ff0000c330300cfc03ff0
noncomputable def c2608tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0833c2ccf080fc20c30b30c233ff43002cc00803c2
noncomputable def c2608tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2608tll c2608tlr
noncomputable def c2608trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fcecff38c033cc33833ce0c03b300e0c33b33ce
noncomputable def c2608trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffc03ff30ffc0fff33cfc00ff00cfcc33f03cfcc0ff
noncomputable def c2608tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49215) c2608trl c2608trr
noncomputable def c2608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212930) c2608tl c2608tr
noncomputable def c2608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2608t⟩
theorem c2608tll_closed : every (GhostNGram.checkLocal c2608M c2608S 2) c2608tll.values = true := by
  decide +kernel
theorem c2608tlr_closed : every (GhostNGram.checkLocal c2608M c2608S 2) c2608tlr.values = true := by
  decide +kernel
theorem c2608tl_closed : every (GhostNGram.checkLocal c2608M c2608S 2) c2608tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2608tll c2608tlr (by decide +kernel) c2608tll_closed c2608tlr_closed
theorem c2608trl_closed : every (GhostNGram.checkLocal c2608M c2608S 2) c2608trl.values = true := by
  decide +kernel
theorem c2608trr_closed : every (GhostNGram.checkLocal c2608M c2608S 2) c2608trr.values = true := by
  decide +kernel
theorem c2608tr_closed : every (GhostNGram.checkLocal c2608M c2608S 2) c2608tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49215) c2608trl c2608trr (by decide +kernel) c2608trl_closed c2608trr_closed
theorem c2608t_closed : every (GhostNGram.checkLocal c2608M c2608S 2) c2608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212930) c2608tl c2608tr (by decide +kernel) c2608tl_closed c2608tr_closed
noncomputable def c2608 : VerifiedNonhalting4 := ⟨c2608M,
  GhostNGram.check_neverHalts c2608M c2608S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2608t_closed)⟩
noncomputable def c2609M : Machine 4 := unpackMachine4 17373583217
noncomputable def c2609tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1ffc00f1c3c7cf000c0c3033c0ff0
noncomputable def c2609tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c23ff4c0233083fd3fc40fdc3f73fd
noncomputable def c2609tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2609tll c2609tlr
noncomputable def c2609trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33333f3b0330ccc3ce3f08c0e333b3ce
noncomputable def c2609trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33f00ff03f0cfc0ff
noncomputable def c2609tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c2609trl c2609trr
noncomputable def c2609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2609tl c2609tr
noncomputable def c2609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2609t⟩
theorem c2609tll_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tll.values = true := by
  decide +kernel
theorem c2609tlr_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tlr.values = true := by
  decide +kernel
theorem c2609tl_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2609tll c2609tlr (by decide +kernel) c2609tll_closed c2609tlr_closed
theorem c2609trl_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609trl.values = true := by
  decide +kernel
theorem c2609trr_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609trr.values = true := by
  decide +kernel
theorem c2609tr_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c2609trl c2609trr (by decide +kernel) c2609trl_closed c2609trr_closed
theorem c2609t_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2609tl c2609tr (by decide +kernel) c2609tl_closed c2609tr_closed
noncomputable def c2609 : VerifiedNonhalting4 := ⟨c2609M,
  GhostNGram.check_neverHalts c2609M c2609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2609t_closed)⟩
noncomputable def c2610M : Machine 4 := unpackMachine4 17373591217
noncomputable def c2610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03f03ff0333f08c0e00fc3c2c3f4c02c3c403030c00f103f73c2
noncomputable def c2610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2610t⟩
theorem c2610t_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610t.values = true := by
  decide +kernel
noncomputable def c2610 : VerifiedNonhalting4 := ⟨c2610M,
  GhostNGram.check_neverHalts c2610M c2610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2610t_closed)⟩
noncomputable def c2611M : Machine 4 := unpackMachine4 17437447217
noncomputable def c2611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc338c0e033b3c233083c23f0bff1f3c4ff1c3c403030c40f133c4c02
noncomputable def c2611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffccff03f0cfc0ff3ccc333ccccfce0f3b3cec0cc03f
noncomputable def c2611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2611tl c2611tr
noncomputable def c2611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2611t⟩
theorem c2611tl_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611tl.values = true := by
  decide +kernel
theorem c2611tr_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611tr.values = true := by
  decide +kernel
theorem c2611t_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2611tl c2611tr (by decide +kernel) c2611tl_closed c2611tr_closed
noncomputable def c2611 : VerifiedNonhalting4 := ⟨c2611M,
  GhostNGram.check_neverHalts c2611M c2611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2611t_closed)⟩
noncomputable def c2612M : Machine 4 := unpackMachine4 17693463217
noncomputable def c2612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0ff30380c20f0b0330f3400d033403100c0cf003c4c02
noncomputable def c2612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2612t⟩
theorem c2612t_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612t.values = true := by
  decide +kernel
noncomputable def c2612 : VerifiedNonhalting4 := ⟨c2612M,
  GhostNGram.check_neverHalts c2612M c2612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2612t_closed)⟩
noncomputable def c2613M : Machine 4 := unpackMachine4 17693471217
noncomputable def c2613tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff0cf3c033f0ccfc00cf0000c030f0cc3c03cf0
noncomputable def c2613tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330233f343002cc008c3cd003c403f100f340fcd
noncomputable def c2613tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c2613tlll c2613tllr
noncomputable def c2613tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c2cf30803c20cf0b30c20fc0b3f020c3083cc2
noncomputable def c2613tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xceccc383f0ecfc3b300e0ff0b3fc20c038330e
noncomputable def c2613tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c2613tlrl c2613tlrr
noncomputable def c2613tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c2613tll c2613tlr
noncomputable def c2613trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cecf33803cec0f3b0cce0c33b30ce033383cce
noncomputable def c2613trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3300cccc33303ccf3fce03f3b0fce0ff38c033
noncomputable def c2613trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c2613trll c2613trlr
noncomputable def c2613trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f030fccc3f00cfc003f333ccc3f333fccc03f
noncomputable def c2613trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff00ffcc3ff03ffc0cff33cfc00ff303fcccff
noncomputable def c2613trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3903) c2613trrl c2613trrr
noncomputable def c2613tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c2613trl c2613trr
noncomputable def c2613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c2613tl c2613tr
noncomputable def c2613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2613t⟩
theorem c2613tlll_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613tlll.values = true := by
  decide +kernel
theorem c2613tllr_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613tllr.values = true := by
  decide +kernel
theorem c2613tll_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c2613tlll c2613tllr (by decide +kernel) c2613tlll_closed c2613tllr_closed
theorem c2613tlrl_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613tlrl.values = true := by
  decide +kernel
theorem c2613tlrr_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613tlrr.values = true := by
  decide +kernel
theorem c2613tlr_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c2613tlrl c2613tlrr (by decide +kernel) c2613tlrl_closed c2613tlrr_closed
theorem c2613tl_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c2613tll c2613tlr (by decide +kernel) c2613tll_closed c2613tlr_closed
theorem c2613trll_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613trll.values = true := by
  decide +kernel
theorem c2613trlr_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613trlr.values = true := by
  decide +kernel
theorem c2613trl_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c2613trll c2613trlr (by decide +kernel) c2613trll_closed c2613trlr_closed
theorem c2613trrl_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613trrl.values = true := by
  decide +kernel
theorem c2613trrr_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613trrr.values = true := by
  decide +kernel
theorem c2613trr_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3903) c2613trrl c2613trrr (by decide +kernel) c2613trrl_closed c2613trrr_closed
theorem c2613tr_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c2613trl c2613trr (by decide +kernel) c2613trl_closed c2613trr_closed
theorem c2613t_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c2613tl c2613tr (by decide +kernel) c2613tl_closed c2613tr_closed
noncomputable def c2613 : VerifiedNonhalting4 := ⟨c2613M,
  GhostNGram.check_neverHalts c2613M c2613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2613t_closed)⟩
noncomputable def c2614M : Machine 4 := unpackMachine4 17693479217
noncomputable def c2614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0ec0cc03f0f34c0200c0cf003c43c2
noncomputable def c2614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2614t⟩
theorem c2614t_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614t.values = true := by
  decide +kernel
noncomputable def c2614 : VerifiedNonhalting4 := ⟨c2614M,
  GhostNGram.check_neverHalts c2614M c2614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2614t_closed)⟩
noncomputable def c2615M : Machine 4 := unpackMachine4 17693495217
noncomputable def c2615tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0803cd03f3430020ffc000f1000c00f300c3c00cf1
noncomputable def c2615tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff000fc0c3f003fcc3f30c0383f0e300cccff3
noncomputable def c2615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c2615tl c2615tr
noncomputable def c2615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2615t⟩
theorem c2615tl_closed : every (GhostNGram.checkLocal c2615M c2615S 2) c2615tl.values = true := by
  decide +kernel
theorem c2615tr_closed : every (GhostNGram.checkLocal c2615M c2615S 2) c2615tr.values = true := by
  decide +kernel
theorem c2615t_closed : every (GhostNGram.checkLocal c2615M c2615S 2) c2615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c2615tl c2615tr (by decide +kernel) c2615tl_closed c2615tr_closed
noncomputable def c2615 : VerifiedNonhalting4 := ⟨c2615M,
  GhostNGram.check_neverHalts c2615M c2615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2615t_closed)⟩
noncomputable def c2616M : Machine 4 := unpackMachine4 17693511217
noncomputable def c2616tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f34cfcd03fc403cd30f343ff0cffc330f0000c030f003fc000f1
noncomputable def c2616tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0b3fc20cf0b33c203f0830c2cc3083f02cc0080f02cfc0803c2
noncomputable def c2616tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c2616tll c2616tlr
noncomputable def c2616trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcccff3300cc03f330fcf33ce0ff3b30cecc03830ce0cf3b3fce
noncomputable def c2616trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff33ffcc0ff00ffcc3ff03cfccf3f300fc033f30cfc00ff
noncomputable def c2616tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 63) c2616trl c2616trr
noncomputable def c2616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2616tl c2616tr
noncomputable def c2616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2616t⟩
theorem c2616tll_closed : every (GhostNGram.checkLocal c2616M c2616S 2) c2616tll.values = true := by
  decide +kernel
theorem c2616tlr_closed : every (GhostNGram.checkLocal c2616M c2616S 2) c2616tlr.values = true := by
  decide +kernel
theorem c2616tl_closed : every (GhostNGram.checkLocal c2616M c2616S 2) c2616tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c2616tll c2616tlr (by decide +kernel) c2616tll_closed c2616tlr_closed
theorem c2616trl_closed : every (GhostNGram.checkLocal c2616M c2616S 2) c2616trl.values = true := by
  decide +kernel
theorem c2616trr_closed : every (GhostNGram.checkLocal c2616M c2616S 2) c2616trr.values = true := by
  decide +kernel
theorem c2616tr_closed : every (GhostNGram.checkLocal c2616M c2616S 2) c2616tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 63) c2616trl c2616trr (by decide +kernel) c2616trl_closed c2616trr_closed
theorem c2616t_closed : every (GhostNGram.checkLocal c2616M c2616S 2) c2616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2616tl c2616tr (by decide +kernel) c2616tl_closed c2616tr_closed
noncomputable def c2616 : VerifiedNonhalting4 := ⟨c2616M,
  GhostNGram.check_neverHalts c2616M c2616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2616t_closed)⟩
noncomputable def c2617M : Machine 4 := unpackMachine4 17693543217
noncomputable def c2617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf308c023308ffd0ff73fdfff4cfdc3c7c3df0c403033c3cf003c7cfd
noncomputable def c2617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fffcfc0ffccff03f0cfcf3fc0ccccef33bfc2cf08fc2303803f
noncomputable def c2617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2617tl c2617tr
noncomputable def c2617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2617t⟩
theorem c2617tl_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tl.values = true := by
  decide +kernel
theorem c2617tr_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tr.values = true := by
  decide +kernel
theorem c2617t_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2617tl c2617tr (by decide +kernel) c2617tl_closed c2617tr_closed
noncomputable def c2617 : VerifiedNonhalting4 := ⟨c2617M,
  GhostNGram.check_neverHalts c2617M c2617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2617t_closed)⟩
noncomputable def c2618M : Machine 4 := unpackMachine4 17693551217
noncomputable def c2618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf08c0233083c2c3c43fd00c0cf003c73fd
noncomputable def c2618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff0cff33f03fc03f3038ccec0cf03f
noncomputable def c2618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2618tl c2618tr
noncomputable def c2618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2618t⟩
theorem c2618tl_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618tl.values = true := by
  decide +kernel
theorem c2618tr_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618tr.values = true := by
  decide +kernel
theorem c2618t_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2618tl c2618tr (by decide +kernel) c2618tl_closed c2618tr_closed
noncomputable def c2618 : VerifiedNonhalting4 := ⟨c2618M,
  GhostNGram.check_neverHalts c2618M c2618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2618t_closed)⟩
noncomputable def c2619M : Machine 4 := unpackMachine4 17693559217
noncomputable def c2619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023ff7ffd30080f100c0cf0f3c03fd
noncomputable def c2619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fc0ff33fc03f303bc0ec0ccc3f
noncomputable def c2619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2619tl c2619tr
noncomputable def c2619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2619t⟩
theorem c2619tl_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619tl.values = true := by
  decide +kernel
theorem c2619tr_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619tr.values = true := by
  decide +kernel
theorem c2619t_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2619tl c2619tr (by decide +kernel) c2619tl_closed c2619tr_closed
noncomputable def c2619 : VerifiedNonhalting4 := ⟨c2619M,
  GhostNGram.check_neverHalts c2619M c2619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2619t_closed)⟩
noncomputable def c2620M : Machine 4 := unpackMachine4 17693575217
noncomputable def c2620tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff400f103fc403fd03fc03ff0000c030f0cc3c33ff0
noncomputable def c2620tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0833c2ccf080fc20c30b30c233ff43002cc00803c2
noncomputable def c2620tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2620tll c2620tlr
noncomputable def c2620trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fcecff38c033cc33833ce0c03b300e0c33b33ce
noncomputable def c2620trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffc03ff30ffc0fff33cfc00ff00cfcc33f03cfcc0ff
noncomputable def c2620tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49215) c2620trl c2620trr
noncomputable def c2620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212930) c2620tl c2620tr
noncomputable def c2620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2620t⟩
theorem c2620tll_closed : every (GhostNGram.checkLocal c2620M c2620S 2) c2620tll.values = true := by
  decide +kernel
theorem c2620tlr_closed : every (GhostNGram.checkLocal c2620M c2620S 2) c2620tlr.values = true := by
  decide +kernel
theorem c2620tl_closed : every (GhostNGram.checkLocal c2620M c2620S 2) c2620tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2620tll c2620tlr (by decide +kernel) c2620tll_closed c2620tlr_closed
theorem c2620trl_closed : every (GhostNGram.checkLocal c2620M c2620S 2) c2620trl.values = true := by
  decide +kernel
theorem c2620trr_closed : every (GhostNGram.checkLocal c2620M c2620S 2) c2620trr.values = true := by
  decide +kernel
theorem c2620tr_closed : every (GhostNGram.checkLocal c2620M c2620S 2) c2620tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49215) c2620trl c2620trr (by decide +kernel) c2620trl_closed c2620trr_closed
theorem c2620t_closed : every (GhostNGram.checkLocal c2620M c2620S 2) c2620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212930) c2620tl c2620tr (by decide +kernel) c2620tl_closed c2620tr_closed
noncomputable def c2620 : VerifiedNonhalting4 := ⟨c2620M,
  GhostNGram.check_neverHalts c2620M c2620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2620t_closed)⟩
noncomputable def c2621M : Machine 4 := unpackMachine4 17693591217
noncomputable def c2621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f08c0233083c2c3c43fd00c0cf003c73fd
noncomputable def c2621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff00ff03f3338fcec0cc33f
noncomputable def c2621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2621tl c2621tr
noncomputable def c2621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2621t⟩
theorem c2621tl_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621tl.values = true := by
  decide +kernel
theorem c2621tr_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621tr.values = true := by
  decide +kernel
theorem c2621t_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2621tl c2621tr (by decide +kernel) c2621tl_closed c2621tr_closed
noncomputable def c2621 : VerifiedNonhalting4 := ⟨c2621M,
  GhostNGram.check_neverHalts c2621M c2621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2621t_closed)⟩
noncomputable def c2622M : Machine 4 := unpackMachine4 17757447217
noncomputable def c2622tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc383f0200f08300e033c43ff1000c000f10c3c43002
noncomputable def c2622tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff000fc0c3f003fcc3f303f38c03303ccccff3
noncomputable def c2622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c2622tl c2622tr
noncomputable def c2622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2622t⟩
theorem c2622tl_closed : every (GhostNGram.checkLocal c2622M c2622S 2) c2622tl.values = true := by
  decide +kernel
theorem c2622tr_closed : every (GhostNGram.checkLocal c2622M c2622S 2) c2622tr.values = true := by
  decide +kernel
theorem c2622t_closed : every (GhostNGram.checkLocal c2622M c2622S 2) c2622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c2622tl c2622tr (by decide +kernel) c2622tl_closed c2622tr_closed
noncomputable def c2622 : VerifiedNonhalting4 := ⟨c2622M,
  GhostNGram.check_neverHalts c2622M c2622S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2622t_closed)⟩
noncomputable def c2623M : Machine 4 := unpackMachine4 16675855237
noncomputable def c2623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffcf08fc230fb0f1333700c00c3c3003c43c2
noncomputable def c2623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2623t⟩
theorem c2623t_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623t.values = true := by
  decide +kernel
noncomputable def c2623 : VerifiedNonhalting4 := ⟨c2623M,
  GhostNGram.check_neverHalts c2623M c2623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2623t_closed)⟩
noncomputable def c2624M : Machine 4 := unpackMachine4 16675855337
noncomputable def c2624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e03fc0cd33343c2003300c00c0c30f0c00f1
noncomputable def c2624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2624t⟩
theorem c2624t_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624t.values = true := by
  decide +kernel
noncomputable def c2624 : VerifiedNonhalting4 := ⟨c2624M,
  GhostNGram.check_neverHalts c2624M c2624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2624t_closed)⟩
noncomputable def c2625M : Machine 4 := unpackMachine4 16675855357
noncomputable def c2625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f80ff33343c230f8c3103c700c00c3c30303000d
noncomputable def c2625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2625t⟩
theorem c2625t_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625t.values = true := by
  decide +kernel
noncomputable def c2625 : VerifiedNonhalting4 := ⟨c2625M,
  GhostNGram.check_neverHalts c2625M c2625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2625t_closed)⟩
noncomputable def c2626M : Machine 4 := unpackMachine4 16675855437
noncomputable def c2626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3e03ff3c233343c23f080cd03c70f100f003030c3c30c0f30cd
noncomputable def c2626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2626t⟩
theorem c2626t_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626t.values = true := by
  decide +kernel
noncomputable def c2626 : VerifiedNonhalting4 := ⟨c2626M,
  GhostNGram.check_neverHalts c2626M c2626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2626t_closed)⟩
noncomputable def c2627M : Machine 4 := unpackMachine4 16675855457
noncomputable def c2627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337c3103c70f130f3c3c00c3c30c0f0c31
noncomputable def c2627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fccfef3f80ff30f80fecf08fc2ff0b0fe
noncomputable def c2627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2627tl c2627tr
noncomputable def c2627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2627t⟩
theorem c2627tl_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627tl.values = true := by
  decide +kernel
theorem c2627tr_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627tr.values = true := by
  decide +kernel
theorem c2627t_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2627tl c2627tr (by decide +kernel) c2627tl_closed c2627tr_closed
noncomputable def c2627 : VerifiedNonhalting4 := ⟨c2627M,
  GhostNGram.check_neverHalts c2627M c2627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2627t_closed)⟩
noncomputable def c2628M : Machine 4 := unpackMachine4 16675855537
noncomputable def c2628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc0fc303c00c3c3033c3c3c
noncomputable def c2628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfe3ff80ff0f343c203c43f13334c3e
noncomputable def c2628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2628tl c2628tr
noncomputable def c2628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2628t⟩
theorem c2628tl_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628tl.values = true := by
  decide +kernel
theorem c2628tr_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628tr.values = true := by
  decide +kernel
theorem c2628t_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2628tl c2628tr (by decide +kernel) c2628tl_closed c2628tr_closed
noncomputable def c2628 : VerifiedNonhalting4 := ⟨c2628M,
  GhostNGram.check_neverHalts c2628M c2628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2628t_closed)⟩
noncomputable def c2629M : Machine 4 := unpackMachine4 16675855557
noncomputable def c2629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03c73fcf3f03fc3ff00fcc3f303c00c3c30f0f0cfc
noncomputable def c2629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff33f83fe3ff8fcd0f08ccd0fc4ff10f34c3e
noncomputable def c2629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2629tl c2629tr
noncomputable def c2629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2629t⟩
theorem c2629tl_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629tl.values = true := by
  decide +kernel
theorem c2629tr_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629tr.values = true := by
  decide +kernel
theorem c2629t_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2629tl c2629tr (by decide +kernel) c2629tl_closed c2629tr_closed
noncomputable def c2629 : VerifiedNonhalting4 := ⟨c2629M,
  GhostNGram.check_neverHalts c2629M c2629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2629t_closed)⟩
noncomputable def c2630M : Machine 4 := unpackMachine4 16739863217
noncomputable def c2630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2c034ccd30080f100c3c3000c70f1
noncomputable def c2630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03fcc3e0f0b3c23f0b003
noncomputable def c2630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2630tl c2630tr
noncomputable def c2630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2630t⟩
theorem c2630tl_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tl.values = true := by
  decide +kernel
theorem c2630tr_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tr.values = true := by
  decide +kernel
theorem c2630t_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2630tl c2630tr (by decide +kernel) c2630tl_closed c2630tr_closed
noncomputable def c2630 : VerifiedNonhalting4 := ⟨c2630M,
  GhostNGram.check_neverHalts c2630M c2630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2630t_closed)⟩
noncomputable def c2631M : Machine 4 := unpackMachine4 16803863217
noncomputable def c2631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2c034ccd30080f100c3c3000c70f1
noncomputable def c2631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03fcc3e0f0b3c23f0b003
noncomputable def c2631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2631tl c2631tr
noncomputable def c2631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2631t⟩
theorem c2631tl_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631tl.values = true := by
  decide +kernel
theorem c2631tr_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631tr.values = true := by
  decide +kernel
theorem c2631t_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2631tl c2631tr (by decide +kernel) c2631tl_closed c2631tr_closed
noncomputable def c2631 : VerifiedNonhalting4 := ⟨c2631M,
  GhostNGram.check_neverHalts c2631M c2631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2631t_closed)⟩
noncomputable def c2632M : Machine 4 := unpackMachine4 16867863217
noncomputable def c2632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x308ccd0008c0203c70f100c3c3000c700d
noncomputable def c2632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc00c03f03fcc3e0f0b3c23f08003
noncomputable def c2632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2632tl c2632tr
noncomputable def c2632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2632t⟩
theorem c2632tl_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632tl.values = true := by
  decide +kernel
theorem c2632tr_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632tr.values = true := by
  decide +kernel
theorem c2632t_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2632tl c2632tr (by decide +kernel) c2632tl_closed c2632tr_closed
noncomputable def c2632 : VerifiedNonhalting4 := ⟨c2632M,
  GhostNGram.check_neverHalts c2632M c2632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2632t_closed)⟩
noncomputable def c2633M : Machine 4 := unpackMachine4 16931863217
noncomputable def c2633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2c034ccd30080f100c3c3000c70f1
noncomputable def c2633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc00c03f03fcc3e0f0b3c23f08003
noncomputable def c2633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2633tl c2633tr
noncomputable def c2633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2633t⟩
theorem c2633tl_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633tl.values = true := by
  decide +kernel
theorem c2633tr_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633tr.values = true := by
  decide +kernel
theorem c2633t_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2633tl c2633tr (by decide +kernel) c2633tl_closed c2633tr_closed
noncomputable def c2633 : VerifiedNonhalting4 := ⟨c2633M,
  GhostNGram.check_neverHalts c2633M c2633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2633t_closed)⟩
noncomputable def c2634M : Machine 4 := unpackMachine4 17059863217
noncomputable def c2634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd333400dc0340cd00c40f100c0c30f0c30f1
noncomputable def c2634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff00300fc0ffcf08fc2030b0c20f08c3e
noncomputable def c2634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2634tl c2634tr
noncomputable def c2634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2634t⟩
theorem c2634tl_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634tl.values = true := by
  decide +kernel
theorem c2634tr_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634tr.values = true := by
  decide +kernel
theorem c2634t_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2634tl c2634tr (by decide +kernel) c2634tl_closed c2634tr_closed
noncomputable def c2634 : VerifiedNonhalting4 := ⟨c2634M,
  GhostNGram.check_neverHalts c2634M c2634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2634t_closed)⟩
noncomputable def c2635M : Machine 4 := unpackMachine4 17187863217
noncomputable def c2635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2c034ccd30080f100c3c3000c70f1
noncomputable def c2635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03fcc3e0f0b3c23f0b003
noncomputable def c2635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2635tl c2635tr
noncomputable def c2635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2635t⟩
theorem c2635tl_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635tl.values = true := by
  decide +kernel
theorem c2635tr_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635tr.values = true := by
  decide +kernel
theorem c2635t_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2635tl c2635tr (by decide +kernel) c2635tl_closed c2635tr_closed
noncomputable def c2635 : VerifiedNonhalting4 := ⟨c2635M,
  GhostNGram.check_neverHalts c2635M c2635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2635t_closed)⟩
noncomputable def c2636M : Machine 4 := unpackMachine4 17251863217
noncomputable def c2636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc308ccd30080c203c70f100c3c3000c700d
noncomputable def c2636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00ff03f03ff003cf08fc230f8c03
noncomputable def c2636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2636tl c2636tr
noncomputable def c2636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2636t⟩
theorem c2636tl_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tl.values = true := by
  decide +kernel
theorem c2636tr_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tr.values = true := by
  decide +kernel
theorem c2636t_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2636tl c2636tr (by decide +kernel) c2636tl_closed c2636tr_closed
noncomputable def c2636 : VerifiedNonhalting4 := ⟨c2636M,
  GhostNGram.check_neverHalts c2636M c2636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2636t_closed)⟩
noncomputable def c2637M : Machine 4 := unpackMachine4 17379863217
noncomputable def c2637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd333400dc0340cd00c40f100c0c30f0c30f1
noncomputable def c2637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03300fc0ffcf08fc2030b0c20f08c3e
noncomputable def c2637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2637tl c2637tr
noncomputable def c2637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2637t⟩
theorem c2637tl_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637tl.values = true := by
  decide +kernel
theorem c2637tr_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637tr.values = true := by
  decide +kernel
theorem c2637t_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2637tl c2637tr (by decide +kernel) c2637tl_closed c2637tr_closed
noncomputable def c2637 : VerifiedNonhalting4 := ⟨c2637M,
  GhostNGram.check_neverHalts c2637M c2637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2637t_closed)⟩
noncomputable def c2638M : Machine 4 := unpackMachine4 17507863217
noncomputable def c2638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2c034ccd30080f100c3c3000c70f1
noncomputable def c2638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03fcc3e0f0b3c23f0b033
noncomputable def c2638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2638tl c2638tr
noncomputable def c2638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2638t⟩
theorem c2638tl_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638tl.values = true := by
  decide +kernel
theorem c2638tr_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638tr.values = true := by
  decide +kernel
theorem c2638t_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2638tl c2638tr (by decide +kernel) c2638tl_closed c2638tr_closed
noncomputable def c2638 : VerifiedNonhalting4 := ⟨c2638M,
  GhostNGram.check_neverHalts c2638M c2638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2638t_closed)⟩
noncomputable def c2639M : Machine 4 := unpackMachine4 17571863217
noncomputable def c2639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c308ccdf334c0203c70f100c3c3000c700d
noncomputable def c2639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffc3300fc0ff30fb033cf08fc2ff08c33
noncomputable def c2639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2639tl c2639tr
noncomputable def c2639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2639t⟩
theorem c2639tl_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639tl.values = true := by
  decide +kernel
theorem c2639tr_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639tr.values = true := by
  decide +kernel
theorem c2639t_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2639tl c2639tr (by decide +kernel) c2639tl_closed c2639tr_closed
noncomputable def c2639 : VerifiedNonhalting4 := ⟨c2639M,
  GhostNGram.check_neverHalts c2639M c2639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2639t_closed)⟩
noncomputable def c2640M : Machine 4 := unpackMachine4 17699863217
noncomputable def c2640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0f3400dc0340cd00c40f100c3c3033c30f1
noncomputable def c2640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcc3ec0cc03f0f0b3c230080c2c308fc2
noncomputable def c2640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2640tl c2640tr
noncomputable def c2640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2640t⟩
theorem c2640tl_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640tl.values = true := by
  decide +kernel
theorem c2640tr_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640tr.values = true := by
  decide +kernel
theorem c2640t_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2640tl c2640tr (by decide +kernel) c2640tl_closed c2640tr_closed
noncomputable def c2640 : VerifiedNonhalting4 := ⟨c2640M,
  GhostNGram.check_neverHalts c2640M c2640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2640t_closed)⟩
noncomputable def c2641M : Machine 4 := unpackMachine4 17827863217
noncomputable def c2641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc308ccd30080c203c70f100c3c3000c700d
noncomputable def c2641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00ff03f03fcc3e0f0b3c23f0b033
noncomputable def c2641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2641tl c2641tr
noncomputable def c2641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2641t⟩
theorem c2641tl_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641tl.values = true := by
  decide +kernel
theorem c2641tr_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641tr.values = true := by
  decide +kernel
theorem c2641t_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2641tl c2641tr (by decide +kernel) c2641tl_closed c2641tr_closed
noncomputable def c2641 : VerifiedNonhalting4 := ⟨c2641M,
  GhostNGram.check_neverHalts c2641M c2641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2641t_closed)⟩
noncomputable def c2642M : Machine 4 := unpackMachine4 16675871217
noncomputable def c2642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3e03fc03ecf08fc2c0f8ccd03370cd03c403030c3c30c3c43c2
noncomputable def c2642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2642t⟩
theorem c2642t_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642t.values = true := by
  decide +kernel
noncomputable def c2642 : VerifiedNonhalting4 := ⟨c2642M,
  GhostNGram.check_neverHalts c2642M c2642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2642t_closed)⟩
noncomputable def c2643M : Machine 4 := unpackMachine4 16739879217
noncomputable def c2643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffc00cfc230fb03f0f08ccd30080f100c3c30c3c73c2
noncomputable def c2643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2643t⟩
theorem c2643t_closed : every (GhostNGram.checkLocal c2643M c2643S 1) c2643t.values = true := by
  decide +kernel
noncomputable def c2643 : VerifiedNonhalting4 := ⟨c2643M,
  GhostNGram.check_neverHalts c2643M c2643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2643t_closed)⟩
noncomputable def c2644M : Machine 4 := unpackMachine4 16803879217
noncomputable def c2644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c23334c0203080f100c3c3000c70f1
noncomputable def c2644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03ff003cf08fc230f803f
noncomputable def c2644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2644tl c2644tr
noncomputable def c2644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2644t⟩
theorem c2644tl_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tl.values = true := by
  decide +kernel
theorem c2644tr_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tr.values = true := by
  decide +kernel
theorem c2644t_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2644tl c2644tr (by decide +kernel) c2644tl_closed c2644tr_closed
noncomputable def c2644 : VerifiedNonhalting4 := ⟨c2644M,
  GhostNGram.check_neverHalts c2644M c2644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2644t_closed)⟩
noncomputable def c2645M : Machine 4 := unpackMachine4 16867879217
noncomputable def c2645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03f03fc0033f08c3ec00c3c20008c02c3c4030f0c00f133373c2
noncomputable def c2645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2645t⟩
theorem c2645t_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645t.values = true := by
  decide +kernel
noncomputable def c2645 : VerifiedNonhalting4 := ⟨c2645M,
  GhostNGram.check_neverHalts c2645M c2645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2645t_closed)⟩
noncomputable def c2646M : Machine 4 := unpackMachine4 16931879217
noncomputable def c2646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0fc0ff000cfc230fb0030f08ccd30080f100c3c30c3c73c2
noncomputable def c2646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2646t⟩
theorem c2646t_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646t.values = true := by
  decide +kernel
noncomputable def c2646 : VerifiedNonhalting4 := ⟨c2646M,
  GhostNGram.check_neverHalts c2646M c2646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2646t_closed)⟩
noncomputable def c2647M : Machine 4 := unpackMachine4 17059879217
noncomputable def c2647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0203370cd33340f100c0c30f0c30f1
noncomputable def c2647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03ff003cf08fc230f803f
noncomputable def c2647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2647tl c2647tr
noncomputable def c2647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2647t⟩
theorem c2647tl_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647tl.values = true := by
  decide +kernel
theorem c2647tr_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647tr.values = true := by
  decide +kernel
theorem c2647t_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2647tl c2647tr (by decide +kernel) c2647tl_closed c2647tr_closed
noncomputable def c2647 : VerifiedNonhalting4 := ⟨c2647M,
  GhostNGram.check_neverHalts c2647M c2647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2647t_closed)⟩
noncomputable def c2648M : Machine 4 := unpackMachine4 17187879217
noncomputable def c2648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffc00cfc230fb03f0f08ccd30080f100c3c30c3c73c2
noncomputable def c2648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2648t⟩
theorem c2648t_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648t.values = true := by
  decide +kernel
noncomputable def c2648 : VerifiedNonhalting4 := ⟨c2648M,
  GhostNGram.check_neverHalts c2648M c2648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2648t_closed)⟩
noncomputable def c2649M : Machine 4 := unpackMachine4 17251879217
noncomputable def c2649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03f03fcc0330fb00300ff3c230083c2c3c4030f0c00f13334fc2
noncomputable def c2649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2649t⟩
theorem c2649t_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649t.values = true := by
  decide +kernel
noncomputable def c2649 : VerifiedNonhalting4 := ⟨c2649M,
  GhostNGram.check_neverHalts c2649M c2649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2649t_closed)⟩
noncomputable def c2650M : Machine 4 := unpackMachine4 17379879217
noncomputable def c2650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0203370cd33340f100c0c30f0c30f1
noncomputable def c2650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03ff033cf08fc230f803f
noncomputable def c2650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2650tl c2650tr
noncomputable def c2650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2650t⟩
theorem c2650tl_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tl.values = true := by
  decide +kernel
theorem c2650tr_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tr.values = true := by
  decide +kernel
theorem c2650t_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2650tl c2650tr (by decide +kernel) c2650tl_closed c2650tr_closed
noncomputable def c2650 : VerifiedNonhalting4 := ⟨c2650M,
  GhostNGram.check_neverHalts c2650M c2650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2650t_closed)⟩
noncomputable def c2651M : Machine 4 := unpackMachine4 17507879217
noncomputable def c2651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffc0ccfc230fb03f0f08ccd30080f100c3c30c3c73c2
noncomputable def c2651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2651t⟩
theorem c2651t_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651t.values = true := by
  decide +kernel
noncomputable def c2651 : VerifiedNonhalting4 := ⟨c2651M,
  GhostNGram.check_neverHalts c2651M c2651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2651t_closed)⟩
noncomputable def c2652M : Machine 4 := unpackMachine4 17571879217
noncomputable def c2652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2f334c020f0b0f100c3c3003c4ccd
noncomputable def c2652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03fcc33ff08c3ec0cfc33
noncomputable def c2652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2652tl c2652tr
noncomputable def c2652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2652t⟩
theorem c2652tl_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652tl.values = true := by
  decide +kernel
theorem c2652tr_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652tr.values = true := by
  decide +kernel
theorem c2652t_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2652tl c2652tr (by decide +kernel) c2652tl_closed c2652tr_closed
noncomputable def c2652 : VerifiedNonhalting4 := ⟨c2652M,
  GhostNGram.check_neverHalts c2652M c2652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2652t_closed)⟩
noncomputable def c2653M : Machine 4 := unpackMachine4 17699879217
noncomputable def c2653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf34ccd0f340f100c3c3033c30f1
noncomputable def c2653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03fcc3e0f0b3c23f0b033
noncomputable def c2653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2653tl c2653tr
noncomputable def c2653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2653t⟩
theorem c2653tl_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653tl.values = true := by
  decide +kernel
theorem c2653tr_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653tr.values = true := by
  decide +kernel
theorem c2653t_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2653tl c2653tr (by decide +kernel) c2653tl_closed c2653tr_closed
noncomputable def c2653 : VerifiedNonhalting4 := ⟨c2653M,
  GhostNGram.check_neverHalts c2653M c2653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2653t_closed)⟩
noncomputable def c2654M : Machine 4 := unpackMachine4 17827879217
noncomputable def c2654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0fc0ff30fb3c23f0b0333308ccd30080f100c3c30c3c43c2
noncomputable def c2654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2654t⟩
theorem c2654t_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654t.values = true := by
  decide +kernel
noncomputable def c2654 : VerifiedNonhalting4 := ⟨c2654M,
  GhostNGram.check_neverHalts c2654M c2654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2654t_closed)⟩
noncomputable def c2655M : Machine 4 := unpackMachine4 16675895237
noncomputable def c2655tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0c0c333f0003300c03c30f000c3030f0c03f0
noncomputable def c2655tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcc03c43cccf30fccc330ccc3c33f0c0333ccc
noncomputable def c2655tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c2655tll c2655tlr
noncomputable def c2655trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f08ccdf3343c2cfc4ff133c7cf10fc7ff1
noncomputable def c2655trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffcff8ffe30f8cfe0ffbffe
noncomputable def c2655tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2655trl c2655trr
noncomputable def c2655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2655tl c2655tr
noncomputable def c2655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2655t⟩
theorem c2655tll_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655tll.values = true := by
  decide +kernel
theorem c2655tlr_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655tlr.values = true := by
  decide +kernel
theorem c2655tl_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c2655tll c2655tlr (by decide +kernel) c2655tll_closed c2655tlr_closed
theorem c2655trl_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655trl.values = true := by
  decide +kernel
theorem c2655trr_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655trr.values = true := by
  decide +kernel
theorem c2655tr_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2655trl c2655trr (by decide +kernel) c2655trl_closed c2655trr_closed
theorem c2655t_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2655tl c2655tr (by decide +kernel) c2655tl_closed c2655tr_closed
noncomputable def c2655 : VerifiedNonhalting4 := ⟨c2655M,
  GhostNGram.check_neverHalts c2655M c2655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2655t_closed)⟩
noncomputable def c2656M : Machine 4 := unpackMachine4 16675895257
noncomputable def c2656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c230f80f100c3c300c30ccd
noncomputable def c2656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2656t⟩
theorem c2656t_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656t.values = true := by
  decide +kernel
noncomputable def c2656 : VerifiedNonhalting4 := ⟨c2656M,
  GhostNGram.check_neverHalts c2656M c2656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2656t_closed)⟩
noncomputable def c2657M : Machine 4 := unpackMachine4 16675895337
noncomputable def c2657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc30c0cf03030cf3c3ff000c3c30fcc000c
noncomputable def c2657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcf3e33f8ffe3f343c2ff300f13334c3e
noncomputable def c2657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2657tl c2657tr
noncomputable def c2657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2657t⟩
theorem c2657tl_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657tl.values = true := by
  decide +kernel
theorem c2657tr_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657tr.values = true := by
  decide +kernel
theorem c2657t_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2657tl c2657tr (by decide +kernel) c2657tl_closed c2657tr_closed
noncomputable def c2657 : VerifiedNonhalting4 := ⟨c2657M,
  GhostNGram.check_neverHalts c2657M c2657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2657t_closed)⟩
noncomputable def c2658M : Machine 4 := unpackMachine4 16675895437
noncomputable def c2658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3cf3f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c2658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffccfe30f8f3e3ff8fcdff37ccd03c4ccd0f343c2
noncomputable def c2658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2658tl c2658tr
noncomputable def c2658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2658t⟩
theorem c2658tl_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658tl.values = true := by
  decide +kernel
theorem c2658tr_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658tr.values = true := by
  decide +kernel
theorem c2658t_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2658tl c2658tr (by decide +kernel) c2658tl_closed c2658tr_closed
noncomputable def c2658 : VerifiedNonhalting4 := ⟨c2658M,
  GhostNGram.check_neverHalts c2658M c2658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2658t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part188
