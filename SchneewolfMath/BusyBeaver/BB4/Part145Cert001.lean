import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c71M : Machine 4 := unpackMachine4 573196477
noncomputable def c71tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c71tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf3430d03370cd0fc73f1ccc40f1c3c400d
noncomputable def c71tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c71tll c71tlr
noncomputable def c71trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33eccfb3c200fb03ecc08f02c008c020c0b0c2
noncomputable def c71trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0c0c3c30ccc30c0f303cff8003c00cf03
noncomputable def c71tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c71trl c71trr
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c71t⟩
theorem c71tll_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tll.values = true := by
  decide +kernel
theorem c71tlr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tlr.values = true := by
  decide +kernel
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c71tll c71tlr (by decide +kernel) c71tll_closed c71tlr_closed
theorem c71trl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71trl.values = true := by
  decide +kernel
theorem c71trr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71trr.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c71trl c71trr (by decide +kernel) c71trl_closed c71trr_closed
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 1856396477
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa8300036158a0c000d856283000028145b23649150a8300002810000000ca040070d92aa8459c364aaa0002800040c00000000601062800018045a2000103000c8d92454
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x45a2364948f28b324a747015001b246ed14006c91b000a364948c194006cb4ab65001b2d2805400003020000c9572e728b3255cb9b4500000c08000324a717
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3473286379697) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1b2401b00018000), (unpackWindows 12 3 5 0x45b2006728b22d1b6500ca2d1400a88a0c54180028000), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 2) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3473286379697) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 3136396477
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x80dd575d0000000ca04aa300037150020374aec410b806eac8000000006014628000180000a0001430aa30000281
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xeabb10c055006e91b000a37498ac00055d84030000842100c00061084030000ec2100c0003a4c817
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014530) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2aec0dd51ba4eab80373b08c21084200018000), (unpackWindows 5 3 5 0x10015455180028000), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 2) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014530) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 4416396477
noncomputable def c74tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x43139baf4410c007375d043001baf4400000032812a8c000dc5410c0e6ebd1862f39ce6e218b80739b8862e39ce6e0002800050c000000006014628000180862e000e6e0aa30000281
noncomputable def c74tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2039ba98c0084e6ea63000a37518ac0003a8c817015401ba86c0004dd4d4300014d2100c00021084030001a42100c0080dd4c32043139cdd740550000302002137530c80003a9a403
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71955855197) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1d4d4dd41ba939cc73980739cdc39b80375348d21084200018000), (unpackWindows 6 3 5 0x10c0010015455180028000), c74t⟩
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tl.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tr.values = true := by
  decide +kernel
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 2) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71955855197) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 8256396477
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x29c32812a0c000d85516ab26c9c02a0c0000a040000003281000a0001030002c14e40c0000000060106280001800001053860116a806c9c0
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x150c9b216c054006c81b000a364148c002cd9052301500000c08054320ab3a2a2d3642aa4a8b0d936552a2d364d954000320a717
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724521519785) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x26c98d939b2036420a7326c00d8c8280018000), (unpackWindows 5 3 5 0x1516015054180028000), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 2) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724521519785) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 10816396477
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xce955d7400000032812a8c000dc540033a4cbc101ae374aac006bd5d2ab0000000006014628000180000a0001430aa30000281
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28dd262b0000e93205c055006e91b00012aba46c0003a4840300012640c0800021084030001242100c00055d2403
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014530) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xe956ae90dd2955c01b9d263a48921084200018000), (unpackWindows 5 3 5 0xaa2a8c00180028000), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 2) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014530) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 15936396477
noncomputable def c77tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xca0668a000050d2a0c0000a041d9806e464ef6601b919268a0000281ec7601bb363b1d800acd8047601bb3611428000180000000006010628000180000a0001033bd9800a464
noncomputable def c77tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d8815976def620565db41de8dd99b9ef7a05666e400e8dd99b9ef7a37666e41d88dd6db1ef62375b6c7bd88156db19a28000dc541d88156db10022375b6c41de81599b9
noncomputable def c77tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722359826197) c77tll c77tlr
noncomputable def c77trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3bd98dd6623003aacbbb1c0028dd66230766055988fbd981566230766375988fb340003a3a0000eb3225c054000030207623765db7bd88dd976decd000028a8054006eb1b
noncomputable def c77trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3b34000ab53ecd001bad4c1debacc8cfef7aab3233c00ebacc8cfef7aeb3233fbdebb2eec7003aab3233c00ebb2eec7ef7aacbbb1c0003b2eec7077aecbbb1c1deaacc8cf
noncomputable def c77tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 128491646663) c77trl c77trr
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2296223597) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1bb205646eb015600dc00280018000), (unpackWindows 14 3 5 0x3bde83bd003b3453bd983b3ef620ec4008f668015054180028000), c77t⟩
theorem c77tll_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tll.values = true := by
  decide +kernel
theorem c77tlr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tlr.values = true := by
  decide +kernel
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722359826197) c77tll c77tlr (by decide +kernel) c77tll_closed c77tlr_closed
theorem c77trl_closed : every (GhostNGram.checkLocal c77M c77S 2) c77trl.values = true := by
  decide +kernel
theorem c77trr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77trr.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 128491646663) c77trl c77trr (by decide +kernel) c77trl_closed c77trr_closed
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 2) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2296223597) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 22336396477
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa8300036152e2c01b2b240000003281000ac92b0f0a8300002810001253ca0716a80718b0c5aa38c62c0002800040c000000006010628000180c5aa000e2c316ac6318b0
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5c462c95b000b164958c0028d925230000c929e5c054006c91b017038b256c05400003020170364aca8b8b0e316552e2d18b2b24b8b00716552e2d18c595405c4592b2a
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 793241635529) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x116486c946311c6201c63160e2c00d8c9280018000), (unpackWindows 6 3 5 0x5c1716015054180028000), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 2) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 793241635529) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 23616396477
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1540000c08aa30003715000ce932914aa30000281000000006014628000180000a00014300000003281
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa37498ac055006e91b0001265246c00032924030000842100c00049084030001492100c0003a4c897
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77140738) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x24ca32921ba401b9d265248921084200018000), (unpackWindows 4 3 5 0x15455180028000), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 2) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77140738) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 4544396477
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc3370f100c40f10034ff0ffc0cf000c0c30f3c0c0c
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f30f0ccf3333ccc3c200cf002cf34fcd030b033
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 10944396477
noncomputable def c81tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0ccfc0f3f00ffc330f0000c030300c3c033f0
noncomputable def c81tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cdc03c400cdc03370f310c033003103cc400f1
noncomputable def c81tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c81tll c81tlr
noncomputable def c81trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc02300080c02c3008cfcd30f340fcdc3f343fcd
noncomputable def c81trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c3c3f3303c3f0f33c0cccc33303ccccf33
noncomputable def c81tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c81trl c81trr
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xccc00), c81t⟩
theorem c81tll_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tll.values = true := by
  decide +kernel
theorem c81tlr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tlr.values = true := by
  decide +kernel
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c81tll c81tlr (by decide +kernel) c81tll_closed c81tlr_closed
theorem c81trl_closed : every (GhostNGram.checkLocal c81M c81S 2) c81trl.values = true := by
  decide +kernel
theorem c81trr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81trr.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c81trl c81trr (by decide +kernel) c81trl_closed c81trr_closed
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 2) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 17344396477
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300d03340f13030031c3c7cf03fc3c3000c0c3033c3ff0
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccff33330cc3333ccf002330b3cd33343cd3f34fc2
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 22464396477
noncomputable def c83tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3c033f0cf3c3f0f00f3c0fcf0cc3c33f300c3c33030000c03030cccc0f0f0
noncomputable def c83tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc30ff0cfcc33330c3cc303f0c0c030fff0fffc03ff03cfc3f3f0cffc0330c
noncomputable def c83tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c83tlll c83tllr
noncomputable def c83tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c370f0dff3c73cf13f3c7000df33c70cf1333c700f1c00c400f1033c43cf1
noncomputable def c83tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cdc0f34fccd0f3373ccdff3370ccd33337c0cdc0334c0cd03337cccd
noncomputable def c83tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c83tlrl c83tlrr
noncomputable def c83tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261900) c83tll c83tlr
noncomputable def c83trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfff34c002cff37cfcd0ff34ffcdc3f37f3cd03f3733cdf0f3433cd3cf34cfcd
noncomputable def c83trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cccc333f30cfc033330cc0333f3f0bc3c233f0bccc2f0308ccc230f08c033
noncomputable def c83trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c83trll c83trlr
noncomputable def c83trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff033f3fccc3f33cfccfff3333ccc0f33c3cccf3330cccf3333fcccfcf33
noncomputable def c83trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3fffcfc3f3f33cffcf3fcfcfff33f03cff333ff0cfc333f3ccff0f3f
noncomputable def c83trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49983) c83trrl c83trrr
noncomputable def c83tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246579) c83trl c83trr
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c83t⟩
theorem c83tlll_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tlll.values = true := by
  decide +kernel
theorem c83tllr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tllr.values = true := by
  decide +kernel
theorem c83tll_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c83tlll c83tllr (by decide +kernel) c83tlll_closed c83tllr_closed
theorem c83tlrl_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tlrl.values = true := by
  decide +kernel
theorem c83tlrr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tlrr.values = true := by
  decide +kernel
theorem c83tlr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c83tlrl c83tlrr (by decide +kernel) c83tlrl_closed c83tlrr_closed
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261900) c83tll c83tlr (by decide +kernel) c83tll_closed c83tlr_closed
theorem c83trll_closed : every (GhostNGram.checkLocal c83M c83S 2) c83trll.values = true := by
  decide +kernel
theorem c83trlr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83trlr.values = true := by
  decide +kernel
theorem c83trl_closed : every (GhostNGram.checkLocal c83M c83S 2) c83trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c83trll c83trlr (by decide +kernel) c83trll_closed c83trlr_closed
theorem c83trrl_closed : every (GhostNGram.checkLocal c83M c83S 2) c83trrl.values = true := by
  decide +kernel
theorem c83trrr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83trrr.values = true := by
  decide +kernel
theorem c83trr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49983) c83trrl c83trrr (by decide +kernel) c83trrl_closed c83trrr_closed
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246579) c83trl c83trr (by decide +kernel) c83trl_closed c83trr_closed
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 2) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 23744396477
noncomputable def c84tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f03cfc0fcf00f3c33cf00cfc030f0cc3c03f30000c03030cfcc0f0f0
noncomputable def c84tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33370ccdc3c3400cdc033400f1c03c4300ccffc0fff0c00c40f0d
noncomputable def c84tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c84tll c84tlr
noncomputable def c84trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3308ccc20ff34c002033080fcdc3f34c3cd00f3703cd0cf34cfcd
noncomputable def c84trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cff0f3fc3ccccf330fcccc3330cccc0333c30cccc33c0ccc0f33
noncomputable def c84tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c84trl c84trr
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xccc00), c84t⟩
theorem c84tll_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tll.values = true := by
  decide +kernel
theorem c84tlr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tlr.values = true := by
  decide +kernel
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c84tll c84tlr (by decide +kernel) c84tll_closed c84tlr_closed
theorem c84trl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84trl.values = true := by
  decide +kernel
theorem c84trr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84trr.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c84trl c84trr (by decide +kernel) c84trl_closed c84trr_closed
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 2) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 25024396477
noncomputable def c85tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x135aebd313ecd6b5ab02ab2000eb013ec8075ab0000000006014628000180000a00014313ec8eb5ab0
noncomputable def c85tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x135ad74f4aa30003815000a3ad74f4aa30000281025e3ad6ba0097d6b5ae800135aebdd00000003281
noncomputable def c85tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23488584424) c85tll c85tlr
noncomputable def c85trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x27d5ad6da80550000302027c3ad6da809f0eb5d654fac3ad59553eb56b5655015401d759409f56b5d65
noncomputable def c85trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x135ae9fec09f0eaccdb027d5ab336c00056baea700015d7520c00056ba997015401c326c0028eba7ab
noncomputable def c85tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91567235) c85trl c85trr
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1368752870997) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b5d56b51d6a01d40018000), (unpackWindows 6 3 5 0x9f00aa001255180028000), c85t⟩
theorem c85tll_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tll.values = true := by
  decide +kernel
theorem c85tlr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tlr.values = true := by
  decide +kernel
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23488584424) c85tll c85tlr (by decide +kernel) c85tll_closed c85tlr_closed
theorem c85trl_closed : every (GhostNGram.checkLocal c85M c85S 2) c85trl.values = true := by
  decide +kernel
theorem c85trr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85trr.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91567235) c85trl c85trr (by decide +kernel) c85trl_closed c85trr_closed
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 2) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1368752870997) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 768396477
noncomputable def c86t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3333ccf00203370cd0ccccf103c70f1f03003030c0c0c00c7cf1
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c86t⟩
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  decide +kernel
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 832396477
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370f1c0340cd00c703100c0c3030300f1
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cccc33f008cc2f30bc33
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 2176396477
noncomputable def c88tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf13033c0c00c303030c0031
noncomputable def c88tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffccccf3f3cf333c3370020cccf33
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c88t⟩
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  decide +kernel
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 3456396477
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f1c3c403100c0c303033031
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccf33c008333cccff33
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 4736396477
noncomputable def c90t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3ccf330ccf333fccf0cdc3c40cd00c403030c0c0c03c7002
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c90t⟩
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  decide +kernel
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 8576396477
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f1c3c7c0c00c0c303030031
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccf33c008333cccff33
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 16256396477
noncomputable def c92tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc334cf103c70f1f3c7c0c00c7c3000c0c303033c31
noncomputable def c92tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33ff3cfc3fccfcf33fccc333f337002cccccf3
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c92t⟩
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tl.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tr.values = true := by
  decide +kernel
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 17536396477
noncomputable def c93tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f1033403100c0c303033031
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccf33f008333cccff33
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c93t⟩
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tl.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 22656396477
noncomputable def c94tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c7f30cc00c400f10cc33330c000c030300c030f30c
noncomputable def c94tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0337fcf1c003400cd0f3c73cf1c33c4ccf1f33c4fcf1
noncomputable def c94tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c94tll c94tlr
noncomputable def c94trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf30333c0cff033f0308c033cc334c0023030bc033
noncomputable def c94trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33f00cff033f30cff30f330ccfc3330c3ccf03f
noncomputable def c94tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197427) c94trl c94trr
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c94t⟩
theorem c94tll_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tll.values = true := by
  decide +kernel
theorem c94tlr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tlr.values = true := by
  decide +kernel
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c94tll c94tlr (by decide +kernel) c94tll_closed c94tlr_closed
theorem c94trl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trl.values = true := by
  decide +kernel
theorem c94trr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trr.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197427) c94trl c94trr (by decide +kernel) c94trl_closed c94trr_closed
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 2) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 1027596477
noncomputable def c95tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x29f29f00031d291147ca7c000c74a4451f29f00359d44a0014a7c00d67512829f29f00359d44a0a7ca880000019300000007515935050000014000000a0c0000057515892831f286140000003000000000000000c005286140000003000000007515890c0000001400d675128
noncomputable def c95tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x5147c359d44a6429451f0d6751299052947c359d44a6400529f0d6751299000147c359d44a647ca51f0d67512990a51488359d459585145220d67516561f29488359d459580005220d67516560529488359d459580145220d67516560a7ca7c000000a64
noncomputable def c95tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 5814781635483992) c95tlll c95tllr
noncomputable def c95tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x51475159351f0529451d4564d47c29f29475159351f0000051d4564d47c00529475159351f147ca51d4564d47c2947ca75159351f1f29f29d4564d47c0147ca75159351f0000529d4564d47c29f28e0000d681d147ca3800035a07414a7ca75159351f1451f29d4564d47c
noncomputable def c95tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0xa7ca1800000d6150000000d67515854a3a068000000c0d000000000003140400000115890c501005286000003585547ca38000c751800052860000001405451451d4564d47c01451475159351f0a51451d4564d47c29f28e00031d4600a7ca18000000501
noncomputable def c95tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2245401881241506940) c95tlrl c95tlrr
noncomputable def c95tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1464030258223401572) c95tll c95tlr
noncomputable def c95trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x14a59d4597e24000051675165f8914a7ca0000197e24a51f28359d4567d5147ca0d675159f5f29f28000065f897ca7ca0d675159f4000528359d4567d14a7ca0d675159f4a51f28031d45f397ca7ca00c7517ce4051f28031d45f395147ca00c7517ce4051f28359d4567d
noncomputable def c95trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x529f2800d674e460147ca00359d3919f29f2800000060251451459d4597e2400052800000060200014a59d4568899f29451675165f8901451459d4597e24001451675165f8929f29459d4597e2547ca51675165f8914a51459d4597e24a51451675165f89
noncomputable def c95trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 5811015406477193) c95trll c95trlr
noncomputable def c95trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x7ca7ca00000c89d800000167515890351451459d456893805145167515a24e29451459d4568939f28e8000000da5a14a51459d456893947ca5167515a24e00051459d4568938014a5167515a24e5147ca00359d391800005167515a24e29f29459d4568939f2945167515a24e
noncomputable def c95trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x145147d67515932b7ca3a000000c75ac05147d67515932b14a51f59d4564cadf2947d67515932b29451f59d4564caca7ca7d67515932b51f29f59d4564cac00001567515932b14a7ca0000d6746df29f28000359d1b00529f59d4564cac00147d67515932b
noncomputable def c95trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 90709712805147) c95trrl c95trrr
noncomputable def c95tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 743642045287452230) c95trl c95trr
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 372095076640513849) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 6 0x359d00031d59d4560000d60d675100000c751589000003000000), (unpackWindows 32 4 6 0x7ca3a051451f29451f01451f7ca51f14a51f00051f51f29f29f29f00529f5145142945140145147ca51414a51400051451f29429f29400529400001451f28e29f28e5147ca2947ca0147ca7ca7ca14a7ca00014a29f286005286000005000000), c95t⟩
theorem c95tlll_closed : every (GhostNGram.checkLocal c95M c95S 3) c95tlll.values = true := by
  decide +kernel
theorem c95tllr_closed : every (GhostNGram.checkLocal c95M c95S 3) c95tllr.values = true := by
  decide +kernel
theorem c95tll_closed : every (GhostNGram.checkLocal c95M c95S 3) c95tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 5814781635483992) c95tlll c95tllr (by decide +kernel) c95tlll_closed c95tllr_closed
theorem c95tlrl_closed : every (GhostNGram.checkLocal c95M c95S 3) c95tlrl.values = true := by
  decide +kernel
theorem c95tlrr_closed : every (GhostNGram.checkLocal c95M c95S 3) c95tlrr.values = true := by
  decide +kernel
theorem c95tlr_closed : every (GhostNGram.checkLocal c95M c95S 3) c95tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2245401881241506940) c95tlrl c95tlrr (by decide +kernel) c95tlrl_closed c95tlrr_closed
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 3) c95tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1464030258223401572) c95tll c95tlr (by decide +kernel) c95tll_closed c95tlr_closed
theorem c95trll_closed : every (GhostNGram.checkLocal c95M c95S 3) c95trll.values = true := by
  decide +kernel
theorem c95trlr_closed : every (GhostNGram.checkLocal c95M c95S 3) c95trlr.values = true := by
  decide +kernel
theorem c95trl_closed : every (GhostNGram.checkLocal c95M c95S 3) c95trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 5811015406477193) c95trll c95trlr (by decide +kernel) c95trll_closed c95trlr_closed
theorem c95trrl_closed : every (GhostNGram.checkLocal c95M c95S 3) c95trrl.values = true := by
  decide +kernel
theorem c95trrr_closed : every (GhostNGram.checkLocal c95M c95S 3) c95trrr.values = true := by
  decide +kernel
theorem c95trr_closed : every (GhostNGram.checkLocal c95M c95S 3) c95trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 90709712805147) c95trrl c95trrr (by decide +kernel) c95trrl_closed c95trrr_closed
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 3) c95tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 743642045287452230) c95trl c95trr (by decide +kernel) c95trl_closed c95trr_closed
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 3) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 372095076640513849) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 1030796477
noncomputable def c96tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1568b5d56a855a2374d4d00028dd36a855a2374daa0002b5d56a8000a0001431568800050c0000000060146280001800000d724600002b5c950c
noncomputable def c96tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aace9b62e40003a6d7150000eab5c562ab00038b90000e48ca04aa300037152a8c0000a062a300002810000000ca062a30003715
noncomputable def c96tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1471216964916) c96tll c96tlr
noncomputable def c96trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15556bac980550000302b4540000c080554daeb268aace9b5d14aab3aad7452aaceab62e62ab3aad8b92aace9b5d162ab3aad745
noncomputable def c96trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb45556bab6c0554daeadbb45536bab6c05555aeadb000156b920c055006e99bb45536bad5ad1555aeb56000136b920ed15006e99b
noncomputable def c96tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3098014051150) c96trl c96trr
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2382425938105) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1aea8dd3ab5d36b80373aad74dad7240018000), (unpackWindows 9 3 5 0x45562aacab46d1500aa8a8c55180028000), c96t⟩
theorem c96tll_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tll.values = true := by
  decide +kernel
theorem c96tlr_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tlr.values = true := by
  decide +kernel
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1471216964916) c96tll c96tlr (by decide +kernel) c96tll_closed c96tlr_closed
theorem c96trl_closed : every (GhostNGram.checkLocal c96M c96S 2) c96trl.values = true := by
  decide +kernel
theorem c96trr_closed : every (GhostNGram.checkLocal c96M c96S 2) c96trr.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3098014051150) c96trl c96trr (by decide +kernel) c96trl_closed c96trr_closed
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 2) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2382425938105) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
