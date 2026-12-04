import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c353M : Machine 4 := unpackMachine4 10471513217
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333d003f4303d0cc0400c10f0f433300c0040c30000c030300f0c03c01
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf0333c0cfe030f800fe00f0cc0c233308030230008cc0230c08003e
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 2) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 20711513217
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f43c130f4c0100c0c300fc00c1
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fc0fe3ff700200f83fe
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 7975513217
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd03070c13304f30300433000c0c30ccc0f01
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33c3c3cf0cfc3c0f833ecc0b0c200fb33e
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 10535513217
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd033f43c010cc0400c10f0c03330000c03030030c03001
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c0c3e00f0c00cf30308ccc233008030230c08003e
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 2) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 16935513217
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdc00bc3d03f4cfd3007c0100c0c30f0c00c1
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff3f83c330fbc3e33f80ff
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 20775513217
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f43c130f4c0100c0c300fc00c1
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fc0fe3ff700200f83fe
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 2983513217
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x91d36ab578980064b55e2da8ea29578b00068a55e2c68ea29400200cdaad0000000c804045ea3a6e00116000080404580066900000000060000036ae180011668e9b8000055c3201
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x22f0034756c8bc4751d5b22f00326d3c00019b57130001a6d5c4c8bc4749b4f22f00336758002000058e0008dab9638045e9b5c395e27a8e92d404599b5c3922c80000c088bc474d9d6
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1617485341877) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1a8e8d1d69b5336b1d44068b6ae8e9a03340030000), (unpackWindows 4 3 5 0x22f0022c0020000), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 2) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1617485341877) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 4263513217
noncomputable def c360tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3168800091900080336ab404580002010000000c80400055c3201c5a20019b20045b6ba6e00000000060000036ae18001160019a43168b6ba6e0
noncomputable def c360tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x238b574dac5c5a266d71a578b00cdac58e2c0336b1578b574dac58e22dae92d404599b5c395e2200192d638880064b55e22dae92d4045e9b5c39
noncomputable def c360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 628415149) c360tll c360tlr
noncomputable def c360trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d1c00cd8d622f15d3635978b36ba8a68e2cdaea2988bc00cd8d60008dab963978b00068a622c80000c0ad1900003020008000163a38b00068a6
noncomputable def c360trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb471a6d756c8bc19b5d5bb47066d756c8bc69b5d5bb4700326d1c8bc5749b47000066d5c4c00069b571322f00326d1ed1c5749b47
noncomputable def c360tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3099984189654) c360trl c360trr
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3395416710249) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x6d75a6d4cdab6aeae9a03340030000), (unpackWindows 8 3 5 0xb47045e238b2f16c5a2022c0020000), c360t⟩
theorem c360tll_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tll.values = true := by
  decide +kernel
theorem c360tlr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tlr.values = true := by
  decide +kernel
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 628415149) c360tll c360tlr (by decide +kernel) c360tll_closed c360tlr_closed
theorem c360trl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360trl.values = true := by
  decide +kernel
theorem c360trr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360trr.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3099984189654) c360trl c360trr (by decide +kernel) c360trl_closed c360trr_closed
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 2) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3395416710249) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 5543513217
noncomputable def c361tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x17383100400040063572d6a02cd5ce35a0010b000004010000000031004b69835771f486a02c000635a0010b00018d100000000000c000000357383002da6000147d20010b35738d68
noncomputable def c361tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x80b69771f8185a80b18d5da7110b68051f818602da0147e06110b69771f8184010b18d5da390042ce35768e4b6910001893500011738d5cb4b6a05ce3572d2da44d5ce24d5a80b00001a51
noncomputable def c361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 200798317532973) c361tll c361tlr
noncomputable def c361trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x6357384c000038d5ce1380b69738d4578b6a000050b7e2da80d5dc2df842da0063515e80b68018d4578000400000b0e10b100000180a02da0000060200010d5ce2c3842da5ce3515e
noncomputable def c361trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x10b68e3573a0e02da38d5ce8380b697389611c42da18d5ce8380b6863573a0c42da0062584780b680189611da61218d5dc3b2da600006489cb6983573922769848e35770ec42da5ce25847
noncomputable def c361tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 464071216337947) c361trl c361trr
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 466241128356465) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0xd5dc38d5c635700050d5ce5ce34018d000180000), (unpackWindows 8 3 6 0x2da8202da10b68b6986a02c010b000100000), c361t⟩
theorem c361tll_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tll.values = true := by
  decide +kernel
theorem c361tlr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tlr.values = true := by
  decide +kernel
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 200798317532973) c361tll c361tlr (by decide +kernel) c361tll_closed c361tlr_closed
theorem c361trl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361trl.values = true := by
  decide +kernel
theorem c361trr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361trr.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 464071216337947) c361trl c361trr (by decide +kernel) c361trl_closed c361trr_closed
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 2) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 466241128356465) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 8103513217
noncomputable def c362tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5da200192d576899344b50001370c80400200cd9ad00089a366b4045d1346d801160000804045800669000000000600000366e180011664d1b600000003201
noncomputable def c362tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8bb00c9a4722ec9a2691c8bb268d8ce000066cdc4c00051b371300080001638002366e58e011666cece4045d1b3b3922c80000c088bb00cd8ce
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1608684618933) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x144d0c9a51b33366d9b934680cd4d1203240030000), (unpackWindows 4 3 5 0x22ec022c0020000), c362t⟩
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tl.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tr.values = true := by
  decide +kernel
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 2) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1608684618933) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 9383513217
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5e27a4e92d404599b5c415e2600192d400200cdaad00089d36ab5789993a4b50000000c804045e93a6b80116000080404580066900000000060000036b0180011664e9ae00005603201
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8bc00c9b4f22f09d26d3c00019b581322dc03275688b72749d5a0001a6d604c00236b058e22f003367588b20000302011664d9d84045e936761000800016388bc274d9d6
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18767109185) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1a4e8c9d69b5336adac13a680cd4e9203240030000), (unpackWindows 4 3 5 0x22f0022c0020000), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 2) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18767109185) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 15783513217
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0ff303f803c3000f800fd300080f3e0cf0400c1033040f30000c030300c007303d
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 2) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 17063513217
noncomputable def c365tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x317880009190116000080400000032010001570c80717880066c80000000060000036ae18001160019a4377880066c8
noncomputable def c365tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8b200003025e2e0336b171bb80cdac5deee0336b177b880064b500080336ab578880064b5c6e200192d404599b5c39
noncomputable def c365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3811917695257) c365tll c365tlr
noncomputable def c365trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x37bd80cd8d622f0033635978d80cd8d6c6f6033635b1bb80068a60008000163800236ae58e5e2e001a29b7bb80068a6
noncomputable def c365trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdef666d777d78d99b5ddfc6f666d777f7bd80c9bc722f00326f1d78d80c9bc7c6f60326f1c8bc19b5ddf
noncomputable def c365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 26957587) c365trl c365trr
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3236526293762) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x19b56d5c03340030000), (unpackWindows 12 3 5 0xdef78ded78d9178deef8ddd78beef1c5e2022c0020000), c365t⟩
theorem c365tll_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tll.values = true := by
  decide +kernel
theorem c365tlr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tlr.values = true := by
  decide +kernel
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3811917695257) c365tll c365tlr (by decide +kernel) c365tll_closed c365tlr_closed
theorem c365trl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365trl.values = true := by
  decide +kernel
theorem c365trr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365trr.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 26957587) c365trl c365trr (by decide +kernel) c365trl_closed c365trr_closed
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 2) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3236526293762) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 20903513217
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfdcc3f43fc10330433c1cc0f43ff00c0040f30000c030300cfc000c1
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffc0fc333ff803c3303fc0f3e303f8c00203ff73ffd000f8c3fe
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 2) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 22183513217
noncomputable def c367t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0ff303f803c3000f800fd300080f3e0cf0400c1033040f30000c030300c007303d
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c367t⟩
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 2) c367t.values = true := by
  decide +kernel
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 8167513217
noncomputable def c368tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304301cc04f01ccc0f3000c0c300cc0c01
noncomputable def c368tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40fdc3f4cfd0cf733d3304fc130f4f3d
noncomputable def c368tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c368tll c368tlr
noncomputable def c368trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fb03e0cfb33e0f0b3c2cc080c2c30803e
noncomputable def c368trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf0f0f3c3030f0c3330cfc3
noncomputable def c368tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c368trl c368trr
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c368t⟩
theorem c368tll_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tll.values = true := by
  decide +kernel
theorem c368tlr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tlr.values = true := by
  decide +kernel
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c368tll c368tlr (by decide +kernel) c368tll_closed c368tlr_closed
theorem c368trl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368trl.values = true := by
  decide +kernel
theorem c368trr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368trr.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c368trl c368trr (by decide +kernel) c368trl_closed c368trr_closed
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 20967513217
noncomputable def c369tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0103043013fc0c01cc04f300fc033000c0c30ccc33f0
noncomputable def c369tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f43fd3cf40fdc3f4c3d0cf73c133043c13f0733d
noncomputable def c369tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c369tll c369tlr
noncomputable def c369trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf80fe00fb03e0cfb0c20f0b3023ff7002030b3c2
noncomputable def c369trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff3f0c0ffc3fccc30f0c0c30ffb3fec30f3c3
noncomputable def c369tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c369trl c369trr
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c369t⟩
theorem c369tll_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tll.values = true := by
  decide +kernel
theorem c369tlr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tlr.values = true := by
  decide +kernel
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c369tll c369tlr (by decide +kernel) c369tll_closed c369tlr_closed
theorem c369trl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369trl.values = true := by
  decide +kernel
theorem c369trr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369trr.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c369trl c369trr (by decide +kernel) c369trl_closed c369trr_closed
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 551513217
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc10c0043c010fc043c30000c03030030c03f30
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c330f08003e030f80f02033f4c00233008cf02
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 615513217
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f43f010030400fd0fcc03001000c030300f0c03c01
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30000c0c0303c0c003e33008cf0230f080c3e
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 2) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 743513237
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0c1c0304c0c10c004f0ccfc33000c10c330c00cf00303030000c30030cc0c330cc
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfcff3f30cfccc3f3f0fcf33f300fcc003ec00fbc0fdc03f4c0fd3000b03f3
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 2) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 743513257
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c307f0c1cc007c0010c00400c10c330f00cfc0303030000c3c030cc0c3f0cc
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfcff3f3fc3cf30f33c3cc03f3f00f8c002000fbc0fdf00f400fdc000830f3
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 2) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 743513277
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f43001cc00400c10c330f0cc000c03030cc0c3f0cc
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcc33f3ccfccf3f3300fbc03ef03f4c002000f803f3
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 2) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 743513337
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c040c1f330f0c3330c010c3000cc030c3000c30303cc330c
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f33fcf33ec0f833e0fcf302c30b0fd33040fdc00803e
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 743513357
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x304003d0f0043ccc0c00433010cc30300c0f0303c30000c030300ccc030cc
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf300fcc0c3e33308003e003cccc0230c080cfd00cf400fd30008c0c2
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 2) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 743513377
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f4c0fd3c30400c10c307f0c10c004f0ccfc3333030000c030300c3333001
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfcff3f30cfcff33e00fcf33f3cccf8033e0ccf8c03e30008003ef00f8f33e
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 2) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 743513557
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0fcc0fd0ff70023ff0c0100c0c3033f00c1
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 8487513217
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5ea764d92d400780cd8d55ea600192d400200cdaad00089b36ab57a999364b50000000c804045d9366e8011600008040458006690000000006000003638180011664d9ba00004703201
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8bd00c9b4f22f49b26d3c00019b1c3f000066d5e4c00059b5793000166c70fc002363858e22f403367188b20000302011666c7584045d9b1d61000800016388bd26cd9c6
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2053953749) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd8e2c9b1936b36266c536680cd4d9203240030000), (unpackWindows 4 3 5 0x22f4022c0020000), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 2) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2053953749) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 11047513217
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd0c3f43c010fc0400c10f0c03f30000c03030030c03001
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c003e030f803f303c08cf020f3f4c00233008c3c2
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 2) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 21287513217
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f43c130f4c0100c0c300fc00c1
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc0fe3ff700200f83fe
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 11111513217
noncomputable def c382tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0c10030430c1cc3043001000c03030cc0c33001
noncomputable def c382tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03e30008003e300f8c0fd3c0f7f03d003f7c0fd
noncomputable def c382tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258241) c382tll c382tlr
noncomputable def c382trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fefccf830fe3c3fb333e30cfbc33e0ccf8f33e
noncomputable def c382trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33f30cf3c33ff3f30cfcf33f33cfcc30cf
noncomputable def c382tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c382trl c382trr
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c382t⟩
theorem c382tll_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tll.values = true := by
  decide +kernel
theorem c382tlr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tlr.values = true := by
  decide +kernel
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258241) c382tll c382tlr (by decide +kernel) c382tll_closed c382tlr_closed
theorem c382trl_closed : every (GhostNGram.checkLocal c382M c382S 2) c382trl.values = true := by
  decide +kernel
theorem c382trr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382trr.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c382trl c382trr (by decide +kernel) c382trl_closed c382trr_closed
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 2) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 11175513217
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30008003e303f7f0c1003f7c0fd0c3073001003073030000c030300c004f0c1
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c33ff0cffcfcf33f33cfcc30cf00fccf33efccf8333ef00f8033ecccf833f3
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 2) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 17575513217
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3d03f4cfd3007c0100c0c30f0c00c1
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff3f83f300fbc3e33f8cff
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 3623513217
noncomputable def c385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f403d30f40fd30040c100c0c300fc03c1
noncomputable def c385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03cc3f3033c0fe3ff700200f83fe
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c385t⟩
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tl.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tr.values = true := by
  decide +kernel
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 4903513217
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f43c130f4c0100c0c300fc00c1
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033c0fe3ff700200f83fe
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 6183513217
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f43c130f40fd0fc0c0100c0c3003c00c1
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f033c3fec00803e03f8033
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 8743513217
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x449973bb5011345ceed400200cb9a50001368c8040005e8b2010008fa2e694044adf45e0011200008040448006590000000006000002e6d18000013bd16400000003201
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x89c196fa47227145be91c0005173693227145ce37800019736930008b9de89c0022e6d48e00093bd12b889200003024e22fa2df34044ae77c510008000123889c19738de
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1342312331213) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x5cef3bd16fa517332e745bccb7ae6d7d16032c0030000), (unpackWindows 4 3 5 0x227002240020000), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 2) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1342312331213) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 10023513217
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4d26032e374044f177dbd0112b8e1944002478bba500017de184400200cbba5011265df6f40005de32010112000080400000032010112b8f16c000000001800000bbbc600044800659000017df16c00006f8b201
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x89a7171c4f0008bbef09c89a1971c4f000065dde4c89a19779ee2269c5de7b800071777932259c5c79880025f7c4ae225865c7988002000048e0112bbee9c489200003020008bbbd2380062efbe62
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1325475084509) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xbef8b8f177df17732efc5c4cb8aeef8f16032c0030000), (unpackWindows 4 3 5 0x226802240020000), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 2) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1325475084509) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 11303513217
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfd0c3f40cfd03f043f010030400fd0c0043f3003fc00c30000c030300f0c03c01
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c0fcf03ff80c3e00ff803f333f08cf0230f08cc020fff4c00203c08003e
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 2) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 12583513217
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3f43cfd0fcf4303d0ccf400fd00f043001003040cf0000c0303003fc00fc1
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c0fcf0033c0f3300fcc0ccf03ff80cfe00ff8003e0fff4c002003f80333
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 2) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 16423513217
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f43c130f4c0100c0c300fc00c1
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc0fe3ff700200f83fe
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 17703513217
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc008ffdfff4cfdf0f40fdf3f43c1f0040c10fc003030c3c303004c3d
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f303ffcff3ffbcfe0ff80fe30fbc3e33fbffe
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 21543513217
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f43c130f4c0100c0c300fc00c1
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc0fe3ff700200f83fe
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 22823513217
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f43c130f4c0100c0c300fc00c1
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc0fe3ff700200f83fe
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 25383513217
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f43c130f4c0100c0c300fc00c1
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc0fe3ff700200f83fe
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 8807513217
noncomputable def c397tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304f0103070c1ccc0f3000c0c300cc0c01
noncomputable def c397tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fdc3f4cfd0ff4f3dcf04fc130f40fd
noncomputable def c397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c397tll c397tlr
noncomputable def c397trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfec0f833eccfb3c2c00b302c30803e
noncomputable def c397trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f3f30ffb3fe0fccff3
noncomputable def c397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c397trl c397trr
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c397t⟩
theorem c397tll_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tll.values = true := by
  decide +kernel
theorem c397tlr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tlr.values = true := by
  decide +kernel
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c397tll c397tlr (by decide +kernel) c397tll_closed c397tlr_closed
theorem c397trl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397trl.values = true := by
  decide +kernel
theorem c397trr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397trr.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c397trl c397trr (by decide +kernel) c397trl_closed c397trr_closed
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 11367513217
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f430fd0fc0400c103f043f300c0040c30000c030300f0c03c01
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f300f3c003e030f803fe03c08cf020f3f4c00233008c3c2
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 2) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 21607513217
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f43c130f4c0100c0c300fc00c1
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc0fe3ff700200f83fe
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 5031513217
noncomputable def c400tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x200cdbad0009fe36eb71898000a190000000c8040003cc32010116dbbe864045dffc6d0c6277ff1b400458006690000000006000005de6180c6260019b400458000201
noncomputable def c400tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdbbcc08002000058ec626dbfe9c48b20000302c4e80000c0a74d80cd8dd5d37fe3637698c7f8dbcda6277ff12d698c00cdbcd5d36033637674dff8d8dd
noncomputable def c400tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2854408447157) c400tll c400tlr
noncomputable def c400trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x313a71b7dfe000066dde4f13a36ffe629d31fe367188ba36ffe62c4e866df7f974c00cd9c69d3003367188ba19b7dbea630001a69a98c5ffc9a622e9c6df6f974c7f8d9c6
noncomputable def c400trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x22e9c6c71bf13a71b1c6f9d31c6dff8c8ba19b1c6fc4e866c71bd74c19b7fe39d3066dff8d74c7f89c4f5d30032713e74c00c9c4f9d31fe2713d74c71b7fe3
noncomputable def c400tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 119240595) c400trl c400trr
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 635331982) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1b7fdffce36e66ddb77ff8d019b77980030000), (unpackWindows 9 3 5 0x53189d30ba6313a1174c626022c0020000), c400t⟩
theorem c400tll_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tll.values = true := by
  decide +kernel
theorem c400tlr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tlr.values = true := by
  decide +kernel
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2854408447157) c400tll c400tlr (by decide +kernel) c400tll_closed c400tlr_closed
theorem c400trl_closed : every (GhostNGram.checkLocal c400M c400S 2) c400trl.values = true := by
  decide +kernel
theorem c400trr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400trr.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 119240595) c400trl c400trr (by decide +kernel) c400trl_closed c400trr_closed
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 2) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 635331982) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 6311513217
noncomputable def c401tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1c91c0179a3489247005e68d20491c0179a3480047005e68d20951c0179a3485247005e68d2047120179a34851c4805e68d20010900018d100000000000c00000064f18300254840006344247120179a348
noncomputable def c401tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x951c5e68e4491247179a39126491b18d65f3d5246c63597cf5c91b18d65f3d0047179a391240004006359250046c63597cf400003c60c401254840000100400000000c40100424d64f5064491b18d65f3d
noncomputable def c401tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1138166334465) c401tlll c401tllr
noncomputable def c401tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x49245e68e4715249179a391c547245e68e4712549179a391c447245e68e47191c9179a391c442545e68e4719095179a391c49521006351657247179a39126491c5e68e4490001179a391c401245e68e471
noncomputable def c401tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1000002438000464f1890e109100000180948440000060200000d64f180949090005d49972424001752664254006359859249179a391c4425400635985124240017526649090005d499
noncomputable def c401tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 502633016648817) c401tlrl c401tlrr
noncomputable def c401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 361861168555081) c401tll c401tlr
noncomputable def c401trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x147120005e62a91c48001798a9c4920005e62a72490d64f6c9a49243593db2611c48001798aa47243593db2612490d64f6c9847243593db2600490d64f6c9895243593db2651c90d64f6c9949243593db26
noncomputable def c401trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1248a0000171b7122800005c6e49240179898e5249005e62639c9240179898e0000063593c4d47240179898e91c9005e6263895240179898e909500000857801240179898e11c9005e6263849240179898e
noncomputable def c401trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 72928961388862) c401trll c401trlr
noncomputable def c401trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x95243597dc6f11c90d65f71bc00043597dc6f11c48018d499e47120063526700490d65f71bd490918d64f537242463593d4c010918d64f5351c48000628dc951c006352471242463593d4e490918d64f53
noncomputable def c401trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x109506351721e425418d45c8752470635949fdc91c18d6527f92470635949fe49243597dc6f00470635949fd49243597dc6f91c90d65f71bc49243597dc6f72490d65f71bc491c18d6527f
noncomputable def c401trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 359695820250223) c401trrl c401trrr
noncomputable def c401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 497606321080887) c401trl c401trr
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 18078751526) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x179863590005cd64f0063593c6000180000), (unpackWindows 29 3 6 0x2492472491492412492472451c90472425490012425486491c72471491c12470951c00472425410952471251c4847127124a4909724254909124240109000100000), c401t⟩
theorem c401tlll_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tlll.values = true := by
  decide +kernel
theorem c401tllr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tllr.values = true := by
  decide +kernel
theorem c401tll_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1138166334465) c401tlll c401tllr (by decide +kernel) c401tlll_closed c401tllr_closed
theorem c401tlrl_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tlrl.values = true := by
  decide +kernel
theorem c401tlrr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tlrr.values = true := by
  decide +kernel
theorem c401tlr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 502633016648817) c401tlrl c401tlrr (by decide +kernel) c401tlrl_closed c401tlrr_closed
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 361861168555081) c401tll c401tlr (by decide +kernel) c401tll_closed c401tlr_closed
theorem c401trll_closed : every (GhostNGram.checkLocal c401M c401S 2) c401trll.values = true := by
  decide +kernel
theorem c401trlr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401trlr.values = true := by
  decide +kernel
theorem c401trl_closed : every (GhostNGram.checkLocal c401M c401S 2) c401trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 72928961388862) c401trll c401trlr (by decide +kernel) c401trll_closed c401trlr_closed
theorem c401trrl_closed : every (GhostNGram.checkLocal c401M c401S 2) c401trrl.values = true := by
  decide +kernel
theorem c401trrr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401trrr.values = true := by
  decide +kernel
theorem c401trr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 359695820250223) c401trrl c401trrr (by decide +kernel) c401trrl_closed c401trrr_closed
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 497606321080887) c401trl c401trr (by decide +kernel) c401trl_closed c401trr_closed
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 2) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 18078751526) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 8871513217
noncomputable def c402tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c1cc3073001cfcc0300100307333003cc33030000c030300ccc03f30
noncomputable def c402tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fd033f400fdcccf73f3d303f43fc1cff0433c10f3073cc1ccf07303d
noncomputable def c402tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c402tll c402tlr
noncomputable def c402trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3e33cf8033e000f8c03e30cfb3ffd3000b33fdcf3f433fd0fff40fc2
noncomputable def c402trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3ccfcf3033ccccf30f3c03f30cfcc0ffe333f8c3fe33ffb33f3
noncomputable def c402tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c402trl c402trr
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c402t⟩
theorem c402tll_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tll.values = true := by
  decide +kernel
theorem c402tlr_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tlr.values = true := by
  decide +kernel
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c402tll c402tlr (by decide +kernel) c402tll_closed c402tlr_closed
theorem c402trl_closed : every (GhostNGram.checkLocal c402M c402S 2) c402trl.values = true := by
  decide +kernel
theorem c402trr_closed : every (GhostNGram.checkLocal c402M c402S 2) c402trr.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c402trl c402trr (by decide +kernel) c402trl_closed c402trr_closed
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 2) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 10151513217
noncomputable def c403tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3043f01cfc073301cc004330103c073f3003cc03f300ccc000300c0c33030cccc03001
noncomputable def c403tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfd303f730fdcfcf7303dcccf400fd0ff0433c1ccf043cc1cc3040cc1cf3073fc1
noncomputable def c403tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c403tll c403tlr
noncomputable def c403trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33e000f8c03e03f0803c230f08cfc23030b3ffd3000b33fdcf3f433fd0fff4ccc2
noncomputable def c403trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf30f3c0fcf3033c33f3ccfcccccf33ff8c3fe03ff8c0fe03cf8cf3e333f803f3
noncomputable def c403tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c403trl c403trr
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c403t⟩
theorem c403tll_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tll.values = true := by
  decide +kernel
theorem c403tlr_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tlr.values = true := by
  decide +kernel
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c403tll c403tlr (by decide +kernel) c403tll_closed c403tlr_closed
theorem c403trl_closed : every (GhostNGram.checkLocal c403M c403S 2) c403trl.values = true := by
  decide +kernel
theorem c403trr_closed : every (GhostNGram.checkLocal c403M c403S 2) c403trr.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c403trl c403trr (by decide +kernel) c403trl_closed c403trr_closed
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 2) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118
