import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c912M : Machine 4 := unpackMachine4 779421297
noncomputable def c912tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2afada769c0016b39ce762aface769c0abeb685a70005ace769c0016b69da70005a80769c0abea01da700ac380001800000000060125380001802e6a000143005ada169c0
noncomputable def c912tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x14928003b1d0158000ec740004e7681500010b42056aa48076815000169da054000000328100016840a0405aced39d8016a3b4e76005ac2d39d8aa920000a040004ed0281
noncomputable def c912tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24388254168) c912tll c912tlr
noncomputable def c912trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3357ced3b55000b685a197357c2d3b55cd5e3b4ed54002c2d3b55000b3b4ed54002ce73b55000b69ced54b9ada7683d2e6b6869ea40028076cb101733b42d540028ed3b55
noncomputable def c912trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcd5f3b42bab35500004830172000eb6b3578ed0aeacd5f0b42ba8002ced0ac2000b39dab080028ed0ac201580000e08002800060e000b0b42b08002da76ac2
noncomputable def c912tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1413715329922) c912trl c912trr
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3527525862693) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2d3b4e76b42c01da769c2d31da769ce739ced085a03b400018000), (unpackWindows 9 3 5 0xb92e6b9abc05666aaaa92a4940028000), c912t⟩
theorem c912tll_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tll.values = true := by
  decide +kernel
theorem c912tlr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tlr.values = true := by
  decide +kernel
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24388254168) c912tll c912tlr (by decide +kernel) c912tll_closed c912tlr_closed
theorem c912trl_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trl.values = true := by
  decide +kernel
theorem c912trr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trr.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1413715329922) c912trl c912trr (by decide +kernel) c912trl_closed c912trr_closed
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 2) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3527525862693) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 843421297
noncomputable def c913tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a80739d8016a39ce76005ace769c0016b69da702afa80039d82e6a000143005ada169c00000000060149380001802b0e000060005a8e769c0
noncomputable def c913tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2aa48003b1d0158000ec7400042d0815000139da0540005a768150000000ca040005a10281016b69ce76005ac2d39d8016b3b4e7600004ed0281
noncomputable def c913tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24375671256) c913tll c913tlr
noncomputable def c913trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ced3b55000b685a194002ce73b55000b69ced54002c2d3b5501733b42d573578073b552e6a3b69ea40028076cb12e6a39da0f40028e73b55
noncomputable def c913trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcd54000120c002da76ac20172000eb6b3578076aea000b3b42b080028e76ac201580000e08002800060e000b0b42b08002ce76ac2
noncomputable def c913tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2930375656322) c913trl c913trr
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3527510813989) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x169da73b0e76b42c01da769c2d3b4e739cc73980739da10b400018000), (unpackWindows 8 3 5 0x1725cd735780accd5555240028000), c913t⟩
theorem c913tll_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tll.values = true := by
  decide +kernel
theorem c913tlr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tlr.values = true := by
  decide +kernel
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24375671256) c913tll c913tlr (by decide +kernel) c913tll_closed c913tlr_closed
theorem c913trl_closed : every (GhostNGram.checkLocal c913M c913S 2) c913trl.values = true := by
  decide +kernel
theorem c913trr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913trr.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2930375656322) c913trl c913trr (by decide +kernel) c913trl_closed c913trr_closed
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 2) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3527510813989) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 907421297
noncomputable def c914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c30f033331
noncomputable def c914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cfcf2c33703233c8c0e
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c914t⟩
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  decide +kernel
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 1035421297
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x139da0540005a7681500013b40a04000000328100016840a040003ed0815016b69ce76005aa5f69c0016b39ce760b9a800050c00000000600ac380001802e6a0025ea005abed39d8
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5c8003adacd54000120c002ce76ac2000a0001838002bed0ac2000b69dab08002bed3b55000a97da194002ce73b55000a01db2c405c812fb55000b69ced540560000382
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23085464349) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x169da73b25f67da769ce739bed0025e00240018000), (unpackWindows 5 3 5 0xb92e6a02b00028000), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 2) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23085464349) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 1099421297
noncomputable def c916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c30f033331
noncomputable def c916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f3c8c0ef03b032f3c40cdc334cf2
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c916t⟩
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tl.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tr.values = true := by
  decide +kernel
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 1163421297
noncomputable def c917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfcf2303b03203370cd33c80f13cc7f310cc403030c3c0cccc70f1
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c917t⟩
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  decide +kernel
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 7691421397
noncomputable def c918t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf00f300c8f0f20c0383331003c4300c000c33030fc030c0cd
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c918t⟩
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 2) c918t.values = true := by
  decide +kernel
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 75421497
noncomputable def c919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4f31fcc40f1f0f033100c303030c3331
noncomputable def c919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f3c8c0ef03b032f3c40cdc334cf2
noncomputable def c919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c919tl c919tr
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c919t⟩
theorem c919tl_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tl.values = true := by
  decide +kernel
theorem c919tr_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tr.values = true := by
  decide +kernel
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c919tl c919tr (by decide +kernel) c919tl_closed c919tr_closed
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 139421497
noncomputable def c920tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16a39ce76005ace739d8016b69da7017ba80039d8016a01ce76005ac1d69c0016a39da700ac380001800000000060105380001802e6a000163005ace769c0
noncomputable def c920tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a768155a0a000ec740003ad0815aad001da0540004e768150000000ca040005a10281016aeb4e76005aced39d8aad00000a040004ed0281
noncomputable def c920tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24388254168) c920tll c920tlr
noncomputable def c920trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ced3b55000b075a194002ce73b55000b69ced54002bad3b550173683ad56abd8073b55cd563b43684b9aced072d000a01db2c40028e73b55
noncomputable def c920trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5c8003adacd56000100c0028e76ac2000b39dab08002da76ac2000aeb42b08002ced0ac25a0a0000e080560000382000a000183aabd8076ac2
noncomputable def c920tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3527659710573) c920trl c920trr
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23085464349) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xb4ed39d873b41d600ed3b4dd69da739ce639cc039ced075a168380018000), (unpackWindows 9 3 5 0x557b01725cd405666abaad0b4140028000), c920t⟩
theorem c920tll_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tll.values = true := by
  decide +kernel
theorem c920tlr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tlr.values = true := by
  decide +kernel
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24388254168) c920tll c920tlr (by decide +kernel) c920tll_closed c920tlr_closed
theorem c920trl_closed : every (GhostNGram.checkLocal c920M c920S 2) c920trl.values = true := by
  decide +kernel
theorem c920trr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920trr.values = true := by
  decide +kernel
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3527659710573) c920trl c920trr (by decide +kernel) c920trl_closed c920trr_closed
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 2) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23085464349) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 203421497
noncomputable def c921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00fcf2303b03203370cd33c80f13cc7f310cc403030c3c3cccc70f1
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c921t⟩
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  decide +kernel
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 267421497
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c30f0f3331
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003c00fcf2c33703233c8c0e
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 395421497
noncomputable def c923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc73313cc7c3c00c0c3030f0331
noncomputable def c923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fcf2303b032c3c40cdc334cf2
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c923t⟩
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tl.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tr.values = true := by
  decide +kernel
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 459421497
noncomputable def c924tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc034f00d003c40c310ccc4000dfc0f0f3f03ffc0f030000c330303c3c00031
noncomputable def c924tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300efc00c3f320c0c833323c3c833cd0ff34c0cd00c340f0d0c334c032
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 5 3 2 0x3f3c3300), c924t⟩
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tl.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tr.values = true := by
  decide +kernel
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 2) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 523421497
noncomputable def c925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c30f0f3331
noncomputable def c925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc0ef038cf203370cdc0cbcf2
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c925t⟩
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tl.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tr.values = true := by
  decide +kernel
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 715421497
noncomputable def c926tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x560003b1d000139da0540005a7681500013b40a04000000328100016840a040003ad0815016b69ce76005ae9d69c0016b39ce762ab4800018000000000600ac380001802e6a000163005abad39d8
noncomputable def c926tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x172000eb6b3558000483000b39dab08002800060e000aeb42b08002da76ac2000ba75a194002da73b55000aeb4ed5405c8f4eb552e6a01e9cb40028076cb1000b39ced540560000382
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3527644560677) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1ead3b4e76d3aceb4ed39ce7375a03d380018000), (unpackWindows 6 3 5 0x5c973501599aac0028000), c926t⟩
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tl.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tr.values = true := by
  decide +kernel
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 2) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3527644560677) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 779421497
noncomputable def c927tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5a8ed39d8016ba75a70005ace739d8016b69ce760b9a800058c0000000060125380001802b0e000060005a80769c0
noncomputable def c927tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16928003b1daad201da0540004e76815000169da0540004ed0281aad20000a04000000328100016840a040003ad0815
noncomputable def c927tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24355092952) c927tll c927tlr
noncomputable def c927trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2e9d6865000b69ced540028ed3b55000aeb4ed5405cc34eb55cd563b43494b9ada1a72d000a01db2c4002ce73b55
noncomputable def c927trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcd56000120c002da76ac20172000eb68002bad0ac201580000e08002800060e000a3b42b08002ce76ac2
noncomputable def c927tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1551154283394) c927trl c927trr
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23085464349) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2d0d5a769ceda75803b3ad31da769ce739bad01da10d380018000), (unpackWindows 8 3 5 0x1725cd405666abaad2b4940028000), c927t⟩
theorem c927tll_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tll.values = true := by
  decide +kernel
theorem c927tlr_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tlr.values = true := by
  decide +kernel
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24355092952) c927tll c927tlr (by decide +kernel) c927tll_closed c927tlr_closed
theorem c927trl_closed : every (GhostNGram.checkLocal c927M c927S 2) c927trl.values = true := by
  decide +kernel
theorem c927trr_closed : every (GhostNGram.checkLocal c927M c927S 2) c927trr.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1551154283394) c927trl c927trr (by decide +kernel) c927trl_closed c927trr_closed
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 2) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23085464349) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 843421497
noncomputable def c928tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x158000ec740005a76815aad2000ec740003ad081500016840a040004ed0281000139da05405abad39d8016b39ce76005ada739d82e6a000163000000001805a4e0000600ac38000180016ba75a7000000003281
noncomputable def c928tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x33558000483000b69dab0805c8003ada000aeb42b080560000382000a0001838002ce76ac2000ba75a194002da73b55000aeb4ed5405cdb4eb552e6a3b69cb40028076cb1000b39ced56ab48000382
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3527645031717) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x1db569da73b69d600eceb4ed39ce7375a16d380018000), (unpackWindows 7 3 5 0x2e4b9a80accd5755a40028000), c928t⟩
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tl.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tr.values = true := by
  decide +kernel
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 2) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3527645031717) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 907421497
noncomputable def c929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfcf2303b03203370cd33c80f13cc7f310cc403030c3c3cccc70f1
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c929t⟩
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  decide +kernel
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 1099421497
noncomputable def c930tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x169da0540560003b1d0000eb420540005a1028100013b40a040004e76815016aeb4e76005ace739d8016b69ce760b9a800058c00000000600ac38000180016a975a7000000003281
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5c8003adacd56000120c002ce76ac2000a0001838002bad0ac2000b69dab08002bad3b55000a975a194002ce73b55000a01db2c405c812eb55000b69ced540560000382
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797387560749) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x169da73b25d675a769ce739bad0025c00240018000), (unpackWindows 5 3 5 0xb92e6a02b00028000), c930t⟩
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tl.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 2) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797387560749) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 1163421497
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337f3103c70f10cc733100c0c30f0f0f31
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333038ccef33bcf200cb03233cb00e
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 1291429297
noncomputable def c932tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cdccf3700f1303c4c0cd3c3c030cc000c30030cc0c000f1
noncomputable def c932tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c0f0ec3c38cf0ec0fc8300e0cccb333200fcb300e
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c932t⟩
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 2) c932tl.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 2) c932tr.values = true := by
  decide +kernel
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 2) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 3851429297
noncomputable def c933tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33033cccffc0f3f00ffc0fff00cfc330f03c3c33030000c030300c3c333f0
noncomputable def c933tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfcd0ff340fcd30f3433cdc3f34c0cd00f3400cd003c700f1c033703cd
noncomputable def c933tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c933tll c933tlr
noncomputable def c933trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff2000383f32c3cc8cf3200fc8c3320ccc80332c00c8c032c0cc80f32
noncomputable def c933trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3cc00f03f3b0fce3033f00ce00f3b0f0e0c0380f0e0033b03ce
noncomputable def c933tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c933trl c933trr
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xccc00), c933t⟩
theorem c933tll_closed : every (GhostNGram.checkLocal c933M c933S 2) c933tll.values = true := by
  decide +kernel
theorem c933tlr_closed : every (GhostNGram.checkLocal c933M c933S 2) c933tlr.values = true := by
  decide +kernel
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 2) c933tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c933tll c933tlr (by decide +kernel) c933tll_closed c933tlr_closed
theorem c933trl_closed : every (GhostNGram.checkLocal c933M c933S 2) c933trl.values = true := by
  decide +kernel
theorem c933trr_closed : every (GhostNGram.checkLocal c933M c933S 2) c933trr.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 2) c933tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c933trl c933trr (by decide +kernel) c933trl_closed c933trr_closed
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 2) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 7691429297
noncomputable def c934tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c33cf0cc3c33f300c3c0f0f0cccc33c300ccc33030000c030300f0c03f30
noncomputable def c934tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcd303343fcc0f33033cc003c73ff03ffc0f3f00cfc333f00ffc030cc
noncomputable def c934tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c934tll c934tlr
noncomputable def c934trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc8cf3230cc8cc3200cc833320ff340fcd33f34c3cd3333403cd0cf34c032
noncomputable def c934trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3cc0cf30c3ccf0f3333c0f0e3003c300e00fc80ff20f038cc0f
noncomputable def c934tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c934trl c934trr
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c934t⟩
theorem c934tll_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tll.values = true := by
  decide +kernel
theorem c934tlr_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tlr.values = true := by
  decide +kernel
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c934tll c934tlr (by decide +kernel) c934tll_closed c934tlr_closed
theorem c934trl_closed : every (GhostNGram.checkLocal c934M c934S 2) c934trl.values = true := by
  decide +kernel
theorem c934trr_closed : every (GhostNGram.checkLocal c934M c934S 2) c934trr.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c934trl c934trr (by decide +kernel) c934trl_closed c934trr_closed
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 2) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 14091429297
noncomputable def c935t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0e300fc03f2300c833320c03800f130334f0f0000c330300c33033cd
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c935t⟩
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 2) c935t.values = true := by
  decide +kernel
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 20491429297
noncomputable def c936tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033403cd0cf303fcc003c433f00ffc030f0000c330303c3c030cc
noncomputable def c936tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff03c38c03f303fc03f203fc8333203f34c03203cc8300e
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c936t⟩
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tl.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tr.values = true := by
  decide +kernel
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 2) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 21771429297
noncomputable def c937tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300cb33cd3cf37c0cdcc3c4c0cd0cf3700f1cc33000f1fc3c00030cc0c0f0f00c33030f1
noncomputable def c937tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03f0fc3b3f0e33c380f0ec3c3bcf0e0c03b03f230fc8f3320cccb333200fc8f00e
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c937t⟩
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tl.values = true := by
  decide +kernel
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tr.values = true := by
  decide +kernel
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 2) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 7691429397
noncomputable def c938tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c3c33cf03fc3ff0f0c0f3000c303030c0cf0
noncomputable def c938tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf370cd3337ccd33c7cf13f300f1c3c40cd
noncomputable def c938tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c938tll c938tlr
noncomputable def c938trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbf3203cb0f20ccb3323f37fcdc0c8f32
noncomputable def c938trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3c00fc03c30fcc38f0e303bc0e0c3bf0e
noncomputable def c938tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c938trl c938trr
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c938t⟩
theorem c938tll_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tll.values = true := by
  decide +kernel
theorem c938tlr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tlr.values = true := by
  decide +kernel
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c938tll c938tlr (by decide +kernel) c938tll_closed c938tlr_closed
theorem c938trl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938trl.values = true := by
  decide +kernel
theorem c938trr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938trr.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c938trl c938trr (by decide +kernel) c938trl_closed c938trr_closed
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 20491429397
noncomputable def c939tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccc3f30c0c3fc3ff03c330f033c0f3000c0c3003c3cf0
noncomputable def c939tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c8fcd0f373cdff37ff103373f1c3c43f13fc70cd
noncomputable def c939tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c939tll c939tlr
noncomputable def c939trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330e3c38c0e003b00e0c3b0f20fcbf32ccc8f3203cb3f2
noncomputable def c939trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33fff3803fc0fc3cecf38cce033b0cef338fce
noncomputable def c939tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c939trl c939trr
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c939t⟩
theorem c939tll_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tll.values = true := by
  decide +kernel
theorem c939tlr_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tlr.values = true := by
  decide +kernel
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c939tll c939tlr (by decide +kernel) c939tll_closed c939tlr_closed
theorem c939trl_closed : every (GhostNGram.checkLocal c939M c939S 1) c939trl.values = true := by
  decide +kernel
theorem c939trr_closed : every (GhostNGram.checkLocal c939M c939S 1) c939trr.values = true := by
  decide +kernel
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c939trl c939trr (by decide +kernel) c939trl_closed c939trr_closed
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 1291429497
noncomputable def c940tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f10c3f330fc003c4f0f0000c3c030cc0c3f0f0
noncomputable def c940tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0323cf37f3cd300c833cdfc3c4c0cdf033733cd
noncomputable def c940tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c940tll c940tlr
noncomputable def c940trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00e30fcbc3f20c03803f2cccc8f332fcccb03f2
noncomputable def c940trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c03cff0effc383f0ec3c38cf0ef3c3b3f0e
noncomputable def c940tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c940trl c940trr
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c940t⟩
theorem c940tll_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tll.values = true := by
  decide +kernel
theorem c940tlr_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tlr.values = true := by
  decide +kernel
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c940tll c940tlr (by decide +kernel) c940tll_closed c940tlr_closed
theorem c940trl_closed : every (GhostNGram.checkLocal c940M c940S 2) c940trl.values = true := by
  decide +kernel
theorem c940trr_closed : every (GhostNGram.checkLocal c940M c940S 2) c940trr.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c940trl c940trr (by decide +kernel) c940trl_closed c940trr_closed
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 2) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 3851429497
noncomputable def c941tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf34c0320cf34c0cdf033733cd003c430fccc3f0f0f0000c33030fc3c300f1
noncomputable def c941tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc38f00ff3c3b0f0e33c383f0e0c03b03f230fc8f3320cccb333200fc80f0e
noncomputable def c941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c941tl c941tr
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c941t⟩
theorem c941tl_closed : every (GhostNGram.checkLocal c941M c941S 2) c941tl.values = true := by
  decide +kernel
theorem c941tr_closed : every (GhostNGram.checkLocal c941M c941S 2) c941tr.values = true := by
  decide +kernel
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 2) c941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c941tl c941tr (by decide +kernel) c941tl_closed c941tr_closed
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 8971429497
noncomputable def c942tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f033f00ffc030f0000c03030cc0c0f0f0
noncomputable def c942tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3400cd30334330d0fff000f10c0343f0d
noncomputable def c942tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c942tll c942tlr
noncomputable def c942tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cf0cf3cf3c0f0e0c0380c0e3c03c0ff203cc803f200cc80fcd000c8c0320ccc8000e
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c942t⟩
theorem c942tll_closed : every (GhostNGram.checkLocal c942M c942S 2) c942tll.values = true := by
  decide +kernel
theorem c942tlr_closed : every (GhostNGram.checkLocal c942M c942S 2) c942tlr.values = true := by
  decide +kernel
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 2) c942tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c942tll c942tlr (by decide +kernel) c942tll_closed c942tlr_closed
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 2) c942tr.values = true := by
  decide +kernel
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 2) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 10251429497
noncomputable def c943t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0e3c03c03f2300c833320c03800f130334f0f0000c330300c3f033cd
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c943t⟩
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 2) c943t.values = true := by
  decide +kernel
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 20491429497
noncomputable def c944t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0e3c0fc03f2300c833320c03800f130334f0f0000c330300c3f033cd
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c944t⟩
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 2) c944t.values = true := by
  decide +kernel
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 23051429497
noncomputable def c945tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffc0c3f033fccffc0f3f00ffc0fff00cfc330f03c3c33030000c030300c3c333f0
noncomputable def c945tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc032000cb003233f340fcdc3f343fcd30f3403cdc0f3700cdc03c400cd3033433cd
noncomputable def c945tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c945tll c945tlr
noncomputable def c945trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f0e0c0380f0ec00380ff200038c00e0fccb0f3233cc83332c0cc8c33203cc803f2
noncomputable def c945trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff3c3fcf3ff0ff3b0fce33f38f03f0cf3b03ce30f3830cec0338c0ce00f380fce
noncomputable def c945tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c945trl c945trr
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xccc00), c945t⟩
theorem c945tll_closed : every (GhostNGram.checkLocal c945M c945S 2) c945tll.values = true := by
  decide +kernel
theorem c945tlr_closed : every (GhostNGram.checkLocal c945M c945S 2) c945tlr.values = true := by
  decide +kernel
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 2) c945tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c945tll c945tlr (by decide +kernel) c945tll_closed c945tlr_closed
theorem c945trl_closed : every (GhostNGram.checkLocal c945M c945S 2) c945trl.values = true := by
  decide +kernel
theorem c945trr_closed : every (GhostNGram.checkLocal c945M c945S 2) c945trr.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 2) c945tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c945trl c945trr (by decide +kernel) c945trl_closed c945trr_closed
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 2) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 7691429597
noncomputable def c946tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff030f0cf0f3c0ff0ccc0f3000c0c300cc3f30
noncomputable def c946tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdc3c4cf133f0ffc03c7cf1
noncomputable def c946tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c946tll c946tlr
noncomputable def c946trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fc8f32fcc80f2c0c8332cf34fcdff37332
noncomputable def c946trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfcc38f0e303bc0e0c3bf0e
noncomputable def c946tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c946trl c946trr
noncomputable def c946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c946tl c946tr
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c946t⟩
theorem c946tll_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tll.values = true := by
  decide +kernel
theorem c946tlr_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tlr.values = true := by
  decide +kernel
theorem c946tl_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c946tll c946tlr (by decide +kernel) c946tll_closed c946tlr_closed
theorem c946trl_closed : every (GhostNGram.checkLocal c946M c946S 1) c946trl.values = true := by
  decide +kernel
theorem c946trr_closed : every (GhostNGram.checkLocal c946M c946S 1) c946trr.values = true := by
  decide +kernel
theorem c946tr_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c946trl c946trr (by decide +kernel) c946trl_closed c946trr_closed
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c946tl c946tr (by decide +kernel) c946tl_closed c946tr_closed
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 20491429597
noncomputable def c947tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c4cfcffc0c3c3ff03f0cfc0cf000c0c30f3c0ff0
noncomputable def c947tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c83323f37fcd00cb0cd0f37ff1cfc4ff103373cd
noncomputable def c947tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c947tll c947tlr
noncomputable def c947trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc38f0ec038c0e0c383f2cfc80f23ccbf32c3c800e
noncomputable def c947trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffff380ffc3fc3cecf38cce033b0cef338fce
noncomputable def c947tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c947trl c947trr
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c947t⟩
theorem c947tll_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tll.values = true := by
  decide +kernel
theorem c947tlr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tlr.values = true := by
  decide +kernel
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c947tll c947tlr (by decide +kernel) c947tll_closed c947tlr_closed
theorem c947trl_closed : every (GhostNGram.checkLocal c947M c947S 1) c947trl.values = true := by
  decide +kernel
theorem c947trr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947trr.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c947trl c947trr (by decide +kernel) c947trl_closed c947trr_closed
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 75437217
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff103343f1cfc4ff1c3c00f100c0c3003c30f1
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf033038cce00cb032c03bcce
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 139437217
noncomputable def c949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f0323038303c3c40cd00c0c3003c70cd
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c949t⟩
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  decide +kernel
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 203437237
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c4cf1f3c4c0c00c303030c00f1
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030c0f3033c0cc0ec0c80f2c3cbc0e
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 203437277
noncomputable def c951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0cf0330380f2c3c8303c3370f10334c0c00c0c3003c7032
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c951t⟩
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  decide +kernel
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 203437297
noncomputable def c952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c303cc0cc0e03cb0f2c00c03203370cd03c403030c0c0cc3c7032
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c952t⟩
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  decide +kernel
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 203437337
noncomputable def c953t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0c300e00c0c00f230334c032303c800f10c033300c0003000300c0c330303003000cd
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c953t⟩
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 2) c953t.values = true := by
  decide +kernel
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 203437357
noncomputable def c954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb00d03370cd03c70f100c0c30303000d
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03300c303cc0c00303cb0f2303b003
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c954t⟩
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tl.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 203437377
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80cdc3340f100c0c3030330f1
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0f00e03cb0f20038c0e
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 203437497
noncomputable def c956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0f3033c0fc03c3c8c0e0c0f03203370cd03c403030c0c3cc3c40f2
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c956t⟩
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  decide +kernel
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 203437537
noncomputable def c957tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ced000bacc000155d7a8005d000bacc63b4002eb30ba9800058c00000000600ac38000180738e0000601da9800058c
noncomputable def c957tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca0408981755f4022755d57d18e70175ee8000a05d7ba0ac70175ee8cb1c05d7ba1ce70175ee8
noncomputable def c957tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1122679500) c957tlll c957tllr
noncomputable def c957tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2b1cbaf72e59962ebdcb97658baf72e5ce70003b1d0000baf60540560003b1d639c000ec740562ebdcb9
noncomputable def c957tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcb1c0001cb8002800060e2b1c0001cb98e70000382639cbaf72e5ce72ebdcb901580000e09ce70000382
noncomputable def c957tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3489441504441) c957tlrl c957tlrr
noncomputable def c957tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49009281) c957tll c957tlr
noncomputable def c957trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1996000b756739d55d5cb80042ebd9c20158002dd58ac7557572e2b1c05d5cbb2c7017572e739c05d5cbb2c7557572e
noncomputable def c957trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x174000e7698e72eab756739cbaadd599962eab756639c002dd59ce7000b7560158baadd59d962eab756
noncomputable def c957trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2033130190678) c957trll c957trlr
noncomputable def c957trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2b3355d59d9cec8175676000b55d59db2cc817567673b4000e76800281756762b3205d59d98ec8175676
noncomputable def c957trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x739c01db4ef2c70076d3b639c01db4ec0028076d3363b355d59d9cecd57567600015ec100cac70076d3b
noncomputable def c957trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3490958497398) c957trrl c957trrr
noncomputable def c957tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1712886659546) c957trl c957trr
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986153940782) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xbaf6aba81755d56002c0018000), (unpackWindows 17 3 5 0x39da63b402e9cecb1d9cb325665ce731cecb1c5639d96332c015800200028000), c957t⟩
theorem c957tlll_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tlll.values = true := by
  decide +kernel
theorem c957tllr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tllr.values = true := by
  decide +kernel
theorem c957tll_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1122679500) c957tlll c957tllr (by decide +kernel) c957tlll_closed c957tllr_closed
theorem c957tlrl_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tlrl.values = true := by
  decide +kernel
theorem c957tlrr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tlrr.values = true := by
  decide +kernel
theorem c957tlr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3489441504441) c957tlrl c957tlrr (by decide +kernel) c957tlrl_closed c957tlrr_closed
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49009281) c957tll c957tlr (by decide +kernel) c957tll_closed c957tlr_closed
theorem c957trll_closed : every (GhostNGram.checkLocal c957M c957S 2) c957trll.values = true := by
  decide +kernel
theorem c957trlr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957trlr.values = true := by
  decide +kernel
theorem c957trl_closed : every (GhostNGram.checkLocal c957M c957S 2) c957trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2033130190678) c957trll c957trlr (by decide +kernel) c957trll_closed c957trlr_closed
theorem c957trrl_closed : every (GhostNGram.checkLocal c957M c957S 2) c957trrl.values = true := by
  decide +kernel
theorem c957trrr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957trrr.values = true := by
  decide +kernel
theorem c957trr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3490958497398) c957trrl c957trrr (by decide +kernel) c957trrl_closed c957trrr_closed
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1712886659546) c957trl c957trr (by decide +kernel) c957trl_closed c957trr_closed
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 2) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986153940782) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 203437557
noncomputable def c958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0cf0330380f2c3c8303c3370f10334c3c00c0c3003c7032
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c958t⟩
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  decide +kernel
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 203437577
noncomputable def c959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203370cd00c80f100c0c3030f30f1
noncomputable def c959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0c0cec3c800e303b0ce
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c959t⟩
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tl.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tr.values = true := by
  decide +kernel
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 1547437217
noncomputable def c960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c00f3c0c303cc0c0c3c0c80cdc3340f100c0c30c3c4c0e
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c960t⟩
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  decide +kernel
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 2827437217
noncomputable def c961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80cdc334ccd00c40f100c0c30f0c30f1
noncomputable def c961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330fc30c00f0c3cf033038303cc0c0c3
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c961t⟩
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tl.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tr.values = true := by
  decide +kernel
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 4107437217
noncomputable def c962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030f0c3cc0cc0e0c0cf0300c80cdc3340f100c0c30c3c7032
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c962t⟩
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  decide +kernel
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 7947437217
noncomputable def c963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd33c7cf103340f100c303030c30f1
noncomputable def c963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc0c0c3c30f303303bc0e0c0cf03
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c963t⟩
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tl.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tr.values = true := by
  decide +kernel
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 10507437217
noncomputable def c964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030f0c3cc0cc0e0c0cf0300c80cdc3340f100c0c30c3c7032
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c964t⟩
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  decide +kernel
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 14347437217
noncomputable def c965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c03f3c0c303cc0c0c3c0c80cdc3340f100c0c30c3c4c0e
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c965t⟩
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  decide +kernel
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 15627437217
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccdc0cb0cdf3c40cd33340f1c3c7c3000c0c3030c4cf1
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33fc30c03fccfcf03fc0c303303bc0ecc0c0c3
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 20747437217
noncomputable def c967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdcfc4ff1ffc40f1c3c40f000c0c30c3c03f1
noncomputable def c967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30c03f3c0ff03030fcce0c0cc0ec0cb00e333b303
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c967t⟩
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  decide +kernel
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 22027437217
noncomputable def c968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c03f3c0c303cc0c0c3c0c80cdc3340f100c0c30c3c4c0e
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c968t⟩
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  decide +kernel
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 395437237
noncomputable def c969tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3030c330cc0300330000c0c030cc0c30330
noncomputable def c969tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c730f1033c400f1f30303c0ccf03030f1
noncomputable def c969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52236) c969tll c969tlr
noncomputable def c969tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cc0c3303ccc0f330e3c038330e3cc3bc0f2f00c8c0f2f03343cf1cf3c4c0cd300c8300e
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c969t⟩
theorem c969tll_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tll.values = true := by
  decide +kernel
theorem c969tlr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tlr.values = true := by
  decide +kernel
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52236) c969tll c969tlr (by decide +kernel) c969tll_closed c969tlr_closed
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tr.values = true := by
  decide +kernel
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 2) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 395437277
noncomputable def c970tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c73ff00303333f0cf3c033f00ffc330f0cfcc030f0cf0c00030cc0c00c30cccc03cf0
noncomputable def c970tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0c330303c0c300e03cc8cf320f0380332300c8cc3203f34cccd00f34c3cd33f34c332
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c970t⟩
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tl.values = true := by
  decide +kernel
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tr.values = true := by
  decide +kernel
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 2) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 395437297
noncomputable def c971tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1303373ff0cf3c333f0030333330cfcc00c30000c33030cf0c330f0
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c3f030f03803030cc0cc33233cc8c03230f34cfcd330c8300e
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c971t⟩
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tl.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 2) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 395437337
noncomputable def c972tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c003c73cf0ccfc33ff0cccc33f30000c33030cf0c330f0
noncomputable def c972tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0ccf320c0383c0e300c8cc3233334c3cd33f34c332
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c972t⟩
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tl.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tr.values = true := by
  decide +kernel
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 2) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 395437377
noncomputable def c973tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303000f1ccfc330f0cf3c33ff0cccc03c30cf0c33030000c03030030c33f30
noncomputable def c973tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0c3f030f038cf320c0380303330c80032300c8c3cd30334cccd33f34c332
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c973t⟩
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tl.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tr.values = true := by
  decide +kernel
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 2) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 395437397
noncomputable def c974tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4c0cdccfc33ff0030333f30cc3c33c30000c33030cccc33cf0
noncomputable def c974tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0c300e0f0380003330c8c33230f34cfcd300c8cf32
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c974t⟩
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tl.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tr.values = true := by
  decide +kernel
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 2) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
