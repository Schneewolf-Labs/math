import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part047
noncomputable def c743M : Machine 4 := unpackMachine4 15407980667
noncomputable def c743tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3f430fd3c3f4f03d03fc4003dfc0f7f0310fff000310c0f000000c003f0000cff000f1
noncomputable def c743tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffff0fffcffff03f3cff8fffe0c3fcf0323fff7fffd03ff433fd3cff7f3fd0fff4f0fe
noncomputable def c743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c743tl c743tr
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c743t⟩
theorem c743tl_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tl.values = true := by
  decide +kernel
theorem c743tr_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tr.values = true := by
  decide +kernel
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 2) c743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c743tl c743tr (by decide +kernel) c743tl_closed c743tr_closed
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 18051180667
noncomputable def c744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c7c3c0000c0030f0031
noncomputable def c744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc32f3c403dc0f7c03
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c744t⟩
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tl.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tr.values = true := by
  decide +kernel
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 20495980667
noncomputable def c745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf433d0ff003103c4fc030f0f000000c003300f3c
noncomputable def c745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ff3fff33fc3fccff3338fcefccbcf2ffcb03f
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c745t⟩
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tl.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tr.values = true := by
  decide +kernel
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 21775980667
noncomputable def c746tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdf76d8b7b70002816f9c42cf6d8b7b70002b62d9c4000000004000028000408000a0022710002be2d9c4
noncomputable def c746tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x116c4a04000000228100000444a04b3d8000ee4df76f8b7b70b3d80efedcdf7603bfb737dd8000ee4
noncomputable def c746tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 772488224476) c746tlll c746tllr
noncomputable def c746tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x166f8b63b67beb62d8edeefad8b63b7bbe9df7dd1016677df7467be9df7dd10166d8b63b67bec5b7dd1000a77c5b34059c5b7dd1000005be25400000088950000d8b62540003e2d895000b16c5b37bbec5b7dd1
noncomputable def c746tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48173697) c746tll c746tlr
noncomputable def c746trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdf7677c5bd77ddc5b16f52cf677c5bd7bbe80ef8edeefaf8b63b405980ef8ed9efa03be3b4b3dc5b16f5
noncomputable def c746trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xeefb16c68d8059c5b1a369efb16c68dbbbe80003829efa00677e7bbe8019df99efa0000e0805980005a2
noncomputable def c746trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24025079289) c746trll c746trlr
noncomputable def c746trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xdf76001dfdc002800b7cf2cf6001dfdcb3a00efbc72ce8f8b6f1f7da3e2dbc7df6803bef1cb3a362dbc7df7c000327cb3f0000cafeefa001fcfa7be9df1a36eefa77c68da7be8007f3e0166002fcfb7da362dbc7
noncomputable def c746tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24056371766) c746trl c746trr
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2731261745389) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xef8c5b102de03bdf16b62d001600200038000), (unpackWindows 7 3 5 0x1ddf67beefbb2cf602cc0028000), c746t⟩
theorem c746tlll_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tlll.values = true := by
  decide +kernel
theorem c746tllr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tllr.values = true := by
  decide +kernel
theorem c746tll_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 772488224476) c746tlll c746tllr (by decide +kernel) c746tlll_closed c746tllr_closed
theorem c746tlr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tlr.values = true := by
  decide +kernel
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48173697) c746tll c746tlr (by decide +kernel) c746tll_closed c746tlr_closed
theorem c746trll_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trll.values = true := by
  decide +kernel
theorem c746trlr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trlr.values = true := by
  decide +kernel
theorem c746trl_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24025079289) c746trll c746trlr (by decide +kernel) c746trll_closed c746trlr_closed
theorem c746trr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trr.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24056371766) c746trl c746trr (by decide +kernel) c746trl_closed c746trr_closed
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 2) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2731261745389) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 21807980667
noncomputable def c747tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff433fd03fc4003d3c3f43ffc000c4303c0000030000cff000f1
noncomputable def c747tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcffffffffc0fc30fffc3fcf0fe3cff8fffd03ff43ffd3c0c8fffe
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c747t⟩
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tl.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tr.values = true := by
  decide +kernel
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 2) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 23046380667
noncomputable def c748tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x293c80cf9ac0032033e6b0b3c80cf9aca4e8033e6b293c8000318ccf20000c6333a00cf9aca4e80000c621dc8000308b7720000c22ddb0000100000000004021db0000100000a0000c2333a0000318
noncomputable def c748tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb76c0027ad000825bbeb400200027ad21dcbd6f9acb772f5be6b21db0009eb4a4f2f5be6b000cbd6f9ac2cf2f5be6b293a3d6f9ac8772033e6b2ddc80cf9accce8f5be6b333cbd6f9ac
noncomputable def c748tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3520934508972) c748tllll c748tlllr
noncomputable def c748tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x876db6efad2ddb6dbbeb48761b6efad29386dbbeb4cce1b6efad2dd86dbbeb40021b6efad21db25bbeb4b76c96efad21d825bbeb4a4e096efad333825bbeb4b76096efad0b386dbbeb4
noncomputable def c748tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb7ade5400019ebcc10000f5bca0400000022810000033ca0400000067952ce8b7ae6f293a19eb9bc000ab7ae6f000299eb9bc2ce8001a6f293a00069bc2ce867ae6f293a2deb9bc
noncomputable def c748tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671115708) c748tllrl c748tllrr
noncomputable def c748tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770986196660) c748tlll c748tllr
noncomputable def c748tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x10eadebcc19e66b7af307b99adebcc19d26b7af3040002debcc10166b7af304199adebcc1ec3a67af30410e99ebcc19c3a67af30679999ebcc19d2667af30419999ebcc1ee6667af307b6e99ebcc1
noncomputable def c748tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2ce8f5bd73693a3d6f5cdb772033d73733c80cf5cd8772033d734002bd6f5cd2cf2033d73733a00cf5cd0032033d734b3a00cf5cdec3ab7af307b6eadebcc1a4e8033d73693c80cf5cd
noncomputable def c748tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2684000058561) c748tlrll c748tlrlr
noncomputable def c748tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x66667af34679999ebcd1016667af3467998006cd1ee66001b34674999ebcd19d26001b3461dcbd6f5cdb772f5bd73693cbd6f5cd0032f5bd734b3cbd6f5cdccf2f5bd7341998006cd1
noncomputable def c748tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xedba67af36410eadebcd99c3a67af367b6e8002cd9043a67af367b0e99ebcd99c3a000b367b99adebcd1043a000b364199adebcd10166b7af346749adebcd19e66b7af347b0e8002cd9
noncomputable def c748tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4095681150161) c748tlrrl c748tlrrr
noncomputable def c748tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3520326989261) c748tlrl c748tlrr
noncomputable def c748tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24052153537) c748tll c748tlr
noncomputable def c748trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x279999eb7e59d2667adf9419999eb7e5000067adf97b0e80067e5edba0019f9405999eb7e5043a0019f9679980067e5ee660019f9674980067e5ec3ab7af367b6eadebcd906660019f9670e80067e5
noncomputable def c748trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xec3ab7adf97b6eadeb7e5043ab7adf96799adeb7e5ee66b7adf9670eadeb7e59d26b7adf940002deb7e50166b7adf97b0e99eb7e5043a67adf9670e99eb7e5edba67adf94199adeb7e5
noncomputable def c748trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4095681148901) c748trlll c748trllr
noncomputable def c748trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb760f5bd7d61db3d6f5f5cce0f5bd7d4b383d6f5f5a4e0f5bd7d61d83d6f5f5b76c033d7d6dd800cf5f5876c033d7d733800cf5f52ce0033d7d693800cf5f58760033d7d40083d6f5f5
noncomputable def c748trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9e66001a8fbb998006a3e9d26001a8f8059bd6fa2e9d26f5be8b81998006a3e0166033e8b810e8000b26edba0002c98059800049a000004b6058000376d8169d26000126a74980cfa2e
noncomputable def c748trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3151228237301) c748trlrl c748trlrr
noncomputable def c748trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2148333045) c748trll c748trlr
noncomputable def c748trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x166ddb774a749b76ddd29e6604b774a749812ddd2066604b774bb99812ddd2ee66b7ae8f8199adeba3e9e66b7ae8fbb9999eba3e066667ae8fa79999eba3e9d26b7ae8f8059812ddd2
noncomputable def c748trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x43a04b6dba70e812db6eec3addb619810eb76d8669c3addb619bb6eb76d8669e66ddb619a749b76d8660666ddb6198000376d8669e66ddb774bb99b76ddd20166ddb619bb99b76d866
noncomputable def c748trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 109982440914) c748trrll c748trrlr
noncomputable def c748trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xcce896edb3c00ca5bb6cf2ce896edb3f33a00096cf000a96edb3e93a25bb6cf2ce80025b3fb6eb76db6e000a0025b3e70eb76db6eedba04b6db810eb76db6eec3addb6dba93a00096cf
noncomputable def c748trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8773b6edb3eddcedbb6cfa4f3b6edb3c00cedbb6cf2cf3b6edb3f33cedbb6cfa4e9b6edb3c002edbb6cf2ce9b6edb3e1dca5bb6cfa4f296edb3f33ca5bb6cfb77296edb3f33a6dbb6cf
noncomputable def c748trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 772194154191) c748trrrl c748trrrr
noncomputable def c748trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4058342677358) c748trrl c748trrr
noncomputable def c748tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2699816778302) c748trl c748trr
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2684000058585) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1b6ed2ddbd6f019eddb4096adeb33d600240030000), (unpackWindows 28 3 5 0xedbbd87670e821db7730ee733cd2792cf20066ddb43b6cce949d0b3a77339e660cce74980b3b7610ec333852702ce000400028000), c748t⟩
theorem c748tllll_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tllll.values = true := by
  decide +kernel
theorem c748tlllr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tlllr.values = true := by
  decide +kernel
theorem c748tlll_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3520934508972) c748tllll c748tlllr (by decide +kernel) c748tllll_closed c748tlllr_closed
theorem c748tllrl_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tllrl.values = true := by
  decide +kernel
theorem c748tllrr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tllrr.values = true := by
  decide +kernel
theorem c748tllr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671115708) c748tllrl c748tllrr (by decide +kernel) c748tllrl_closed c748tllrr_closed
theorem c748tll_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770986196660) c748tlll c748tllr (by decide +kernel) c748tlll_closed c748tllr_closed
theorem c748tlrll_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tlrll.values = true := by
  decide +kernel
theorem c748tlrlr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tlrlr.values = true := by
  decide +kernel
theorem c748tlrl_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2684000058561) c748tlrll c748tlrlr (by decide +kernel) c748tlrll_closed c748tlrlr_closed
theorem c748tlrrl_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tlrrl.values = true := by
  decide +kernel
theorem c748tlrrr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tlrrr.values = true := by
  decide +kernel
theorem c748tlrr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4095681150161) c748tlrrl c748tlrrr (by decide +kernel) c748tlrrl_closed c748tlrrr_closed
theorem c748tlr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3520326989261) c748tlrl c748tlrr (by decide +kernel) c748tlrl_closed c748tlrr_closed
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24052153537) c748tll c748tlr (by decide +kernel) c748tll_closed c748tlr_closed
theorem c748trlll_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trlll.values = true := by
  decide +kernel
theorem c748trllr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trllr.values = true := by
  decide +kernel
theorem c748trll_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4095681148901) c748trlll c748trllr (by decide +kernel) c748trlll_closed c748trllr_closed
theorem c748trlrl_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trlrl.values = true := by
  decide +kernel
theorem c748trlrr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trlrr.values = true := by
  decide +kernel
theorem c748trlr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3151228237301) c748trlrl c748trlrr (by decide +kernel) c748trlrl_closed c748trlrr_closed
theorem c748trl_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2148333045) c748trll c748trlr (by decide +kernel) c748trll_closed c748trlr_closed
theorem c748trrll_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trrll.values = true := by
  decide +kernel
theorem c748trrlr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trrlr.values = true := by
  decide +kernel
theorem c748trrl_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 109982440914) c748trrll c748trrlr (by decide +kernel) c748trrll_closed c748trrlr_closed
theorem c748trrrl_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trrrl.values = true := by
  decide +kernel
theorem c748trrrr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trrrr.values = true := by
  decide +kernel
theorem c748trrr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 772194154191) c748trrrl c748trrrr (by decide +kernel) c748trrrl_closed c748trrrr_closed
theorem c748trr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4058342677358) c748trrl c748trrr (by decide +kernel) c748trrl_closed c748trrr_closed
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2699816778302) c748trl c748trr (by decide +kernel) c748trl_closed c748trr_closed
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 2) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2684000058585) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 23049580667
noncomputable def c749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc73f133c40f1c3c7cf100c4cfcf3f0c3c0000c00f0f3031
noncomputable def c749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcfce0f3b3ceff3b0fdf0cb03dffc403d03f7c0e
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c749t⟩
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tl.values = true := by
  decide +kernel
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tr.values = true := by
  decide +kernel
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 23062380667
noncomputable def c750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3ce33ffcf2f0cbf32ffc80f13cf00313c00000300030030f003d
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c750t⟩
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  decide +kernel
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 23065580667
noncomputable def c751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33130f0f3c00c4cc00000c003c00fc0
noncomputable def c751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffffc83ce33fff3200f433df0cbcf2
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c751t⟩
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tl.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tr.values = true := by
  decide +kernel
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 23078380667
noncomputable def c752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf4c3d03c7ffc00c43f1f3f3c3c33f3c000000c0030f0ffc
noncomputable def c752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff3ffbcfe0ffbffef0c8ffdfff7cfd03f4cfd0ff7c3e
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c752t⟩
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tl.values = true := by
  decide +kernel
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tr.values = true := by
  decide +kernel
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 23081580667
noncomputable def c753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f43f1f0c40f100f4cfc3ff3c000000c0030f0031
noncomputable def c753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcffef3f83fefffbffdf0c83fd33f7cfd3ff7c3e
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c753t⟩
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tl.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tr.values = true := by
  decide +kernel
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 23084780667
noncomputable def c754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ff8cfef3f8ffef0c80f100f4c3c0000c0000c7c3e
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c754t⟩
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  decide +kernel
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 23087980667
noncomputable def c755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff00f7c320ff80310000c0030f00f1
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c755t⟩
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  decide +kernel
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 23094380667
noncomputable def c756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c3c3cf003133003c00000c003c00fc0
noncomputable def c756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffffc83fe33fff3200f433df0cbcf2
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c756t⟩
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tl.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tr.values = true := by
  decide +kernel
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 23097580667
noncomputable def c757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d00c40f10fc4cfc0000c0030f0ffc
noncomputable def c757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3fefffbc3e0ff4ffdf0cbcfe
noncomputable def c757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c757tl c757tr
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c757t⟩
theorem c757tl_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tl.values = true := by
  decide +kernel
theorem c757tr_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tr.values = true := by
  decide +kernel
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c757tl c757tr (by decide +kernel) c757tl_closed c757tr_closed
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 24707180667
noncomputable def c758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f3c00c4f000000c000c00c3c
noncomputable def c758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffff2f0cbf32f3c83c3
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c758t⟩
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tl.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tr.values = true := by
  decide +kernel
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 24771180667
noncomputable def c759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c00c43313300fc00000c003c00c3c
noncomputable def c759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0f0ccff0fffcf20cf7c32fccbff2
noncomputable def c759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c759tl c759tr
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c759t⟩
theorem c759tl_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tl.values = true := by
  decide +kernel
theorem c759tr_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tr.values = true := by
  decide +kernel
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c759tl c759tr (by decide +kernel) c759tl_closed c759tr_closed
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 24835180667
noncomputable def c760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3200c40f100f4c3c0000c003c00f3c
noncomputable def c760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc0c3fccbcf2ffc83c3
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c760t⟩
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tl.values = true := by
  decide +kernel
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tr.values = true := by
  decide +kernel
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 25347180667
noncomputable def c761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c3c3cf003133003c00000c003c00fc0
noncomputable def c761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3fffccbcf200f433df0cbff2
noncomputable def c761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c761tl c761tr
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c761t⟩
theorem c761tl_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tl.values = true := by
  decide +kernel
theorem c761tr_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tr.values = true := by
  decide +kernel
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c761tl c761tr (by decide +kernel) c761tl_closed c761tr_closed
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 25475180667
noncomputable def c762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff0fffc320fc83f300c40f10000c0030f003d
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c762t⟩
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  decide +kernel
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 778380767
noncomputable def c763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c403130c4c3c0000c00f000cfc
noncomputable def c763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0ce0f3800200f4c3d03f400e
noncomputable def c763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c763tl c763tr
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c763t⟩
theorem c763tl_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tl.values = true := by
  decide +kernel
theorem c763tr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tr.values = true := by
  decide +kernel
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c763tl c763tr (by decide +kernel) c763tl_closed c763tr_closed
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 75980767
noncomputable def c764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f003130c7c0000030003000c3c
noncomputable def c764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c0ce0f3803200f4c3d03f400e
noncomputable def c764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c764tl c764tr
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c764t⟩
theorem c764tl_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tl.values = true := by
  decide +kernel
theorem c764tr_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tr.values = true := by
  decide +kernel
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c764tl c764tr (by decide +kernel) c764tl_closed c764tr_closed
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 139980767
noncomputable def c765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c7c3c0000c0030f0031
noncomputable def c765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f0ce333b00ec0f403200380ce
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c765t⟩
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tl.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tr.values = true := by
  decide +kernel
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 715980767
noncomputable def c766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0ce0f3803230f40fd00383f100c40f130f00003003c0033f003d
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c766t⟩
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  decide +kernel
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 779980767
noncomputable def c767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3df0c40f10fc4cfc3ff3c000000c0030f0031
noncomputable def c767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce30cc03200380ce0ff4ffd03f4cfdf3f7ffd
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c767t⟩
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tl.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tr.values = true := by
  decide +kernel
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 1099980767
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf38c3300380fd00c80ce0fc403103c4c3c0000c0033f003d
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 3855500767
noncomputable def c769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4fc030f0f3c0300cc00000c003c003c0
noncomputable def c769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c3f2033800f00c833203c403d0cf40f2
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c769t⟩
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tl.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tr.values = true := by
  decide +kernel
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 16653260767
noncomputable def c770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c7c3c0000c0030f0031
noncomputable def c770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccce00fc0ce00f703d300b0ce
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c770t⟩
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tl.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tr.values = true := by
  decide +kernel
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 16653900767
noncomputable def c771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3130f033c3cf0f000000c000c0003c
noncomputable def c771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0ce00fc0c200f4c023c08cc2
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c771t⟩
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tl.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tr.values = true := by
  decide +kernel
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 16654860767
noncomputable def c772tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fd000f4f03d0ffc400f103fc73ff1000c433fc3cff3f0000000030000c0f0f031
noncomputable def c772tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcc3ff000fc3fcecff38c03fcc33800ce0c338303200ff4c3fdcc0c80fce
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c772t⟩
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tl.values = true := by
  decide +kernel
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tr.values = true := by
  decide +kernel
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 2) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 16655500767
noncomputable def c773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc00c4c3c3cf00fc33003c00000c003c00fc0
noncomputable def c773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfc3f23fc80ce30c8f3203c403d0cf4cf2
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c773t⟩
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tl.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tr.values = true := by
  decide +kernel
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 17996940767
noncomputable def c774tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4cfc3ff3c0000030003000c3c
noncomputable def c774tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c3d03f403df0c40f10fc4c3d
noncomputable def c774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c774tll c774tlr
noncomputable def c774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc03f300fc0303383fd3ff7ffd0f38c3f
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c774t⟩
theorem c774tll_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tll.values = true := by
  decide +kernel
theorem c774tlr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tlr.values = true := by
  decide +kernel
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c774tll c774tlr (by decide +kernel) c774tll_closed c774tlr_closed
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tr.values = true := by
  decide +kernel
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 218380767
noncomputable def c775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c30c0800e03380f100f4c3c0000c0000c4002
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c775t⟩
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  decide +kernel
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 858380767
noncomputable def c776t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cc0033300cc300e00c08000e003383002000f40002000c400000c000303c003c73002
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c776t⟩
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 2) c776t.values = true := by
  decide +kernel
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 795180767
noncomputable def c777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff003130f0f3c33f3f00f303c000000c003c03fc0
noncomputable def c777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce00cc0fd0c080ce00f4c3d3cc40f10fc4f3d
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c777t⟩
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tl.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tr.values = true := by
  decide +kernel
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 219980767
noncomputable def c778t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc30f30033c00cc00ecc0c803320033bc032000f4c032000c400000c000303c003c43032
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fc300), c778t⟩
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 2) c778t.values = true := by
  decide +kernel
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 859980767
noncomputable def c779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccc33f0cfc0e0038c0e033bc3200f403200c40003000c3c03c4332
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c779t⟩
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  decide +kernel
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 222860767
noncomputable def c780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d00c40f10fc4cfc0000c0030f0ffc
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3030fc80ce0f38ffd03f4cfd0ff40f2
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c780t⟩
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tl.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 1564940767
noncomputable def c781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0ce0c0c0c300c40f10000c0030f003d
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c781t⟩
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  decide +kernel
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 542860767
noncomputable def c782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff003130f0f3c33f3f00f303c000000c003c03fc0
noncomputable def c782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce0c0c0fd00c80ce00f4c3d3cc40f10fc4f3d
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c782t⟩
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tl.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tr.values = true := by
  decide +kernel
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 8476940767
noncomputable def c783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f333833300f40f133c40cefcf3c3c3cf0f000000c0030f0031
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c783t⟩
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  decide +kernel
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 21276940767
noncomputable def c784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf00c00000c003c00cc0
noncomputable def c784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0338cce0ccc03d0cc40f133c433d
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c784t⟩
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tl.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tr.values = true := by
  decide +kernel
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 861100767
noncomputable def c785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc03d33080ce30f00310000c00c0f00f1
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c785t⟩
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  decide +kernel
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 862860767
noncomputable def c786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f40f10fc403d33f0ffc0000c0030f0031
noncomputable def c786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333fc80ce0f3bffdf3f43fd3ff4cf2
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c786t⟩
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tl.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tr.values = true := by
  decide +kernel
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 8604940767
noncomputable def c787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c0ce0ccccf300c40f10000c0030f003d
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c787t⟩
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  decide +kernel
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 21404940767
noncomputable def c788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fccf30f383333fcc03d00c40f133f00003000c3c3ff00ce
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c788t⟩
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  decide +kernel
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 106380767
noncomputable def c789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1f0f00310000c0030f3031
noncomputable def c789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003c3f8cfef3fbc3ec0f7c0230f80fe
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c789t⟩
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tl.values = true := by
  decide +kernel
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tr.values = true := by
  decide +kernel
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 170380767
noncomputable def c790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1f0f00310000c0030f3031
noncomputable def c790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003c3f8cfef3fbc3ec0f7c0230f80fe
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c790t⟩
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tl.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tr.values = true := by
  decide +kernel
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 426380767
noncomputable def c791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f4cfd30f43f100f7c3d00c4cfc3ff3c000000c0030f00f1
noncomputable def c791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffec00c3fe33fbcfe3ff8c3ef0fbffd0ff4ffdf0080fe
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c791t⟩
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tl.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tr.values = true := by
  decide +kernel
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 490380767
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfd30f7c3d0fc7c3103c403d00c4cfc3ff3c000000c0030f0c31
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffb0030ff8cfef3f8ffef0fbc0230f8ffdf3f43fdfff40fe
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 746380767
noncomputable def c793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1f0f00310000c0030f3031
noncomputable def c793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c3f8cfef3fbc3ec0f7c0230f80fe
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c793t⟩
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tl.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tr.values = true := by
  decide +kernel
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 810380767
noncomputable def c794tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c7cfc3ff3ffc30f3c3c0000c00f000cfc
noncomputable def c794tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4ff1ffc403df3c43f103c70f133c73f1
noncomputable def c794tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c794tll c794tlr
noncomputable def c794trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00b3fd3ff7ffd33f7cfdf0f40fdc3f43fd
noncomputable def c794trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf3fe3ffbffe33fbcfef0f80fec3f83fe
noncomputable def c794tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c794trl c794trr
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c794t⟩
theorem c794tll_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tll.values = true := by
  decide +kernel
theorem c794tlr_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tlr.values = true := by
  decide +kernel
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c794tll c794tlr (by decide +kernel) c794tll_closed c794tlr_closed
theorem c794trl_closed : every (GhostNGram.checkLocal c794M c794S 1) c794trl.values = true := by
  decide +kernel
theorem c794trr_closed : every (GhostNGram.checkLocal c794M c794S 1) c794trr.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c794trl c794trr (by decide +kernel) c794trl_closed c794trr_closed
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 23083180767
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffc0230f80fe00c40f10000c0030f003d
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 107980767
noncomputable def c796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3d00f4c3d03c4c31f0c43f13ff0c3c33f0c000003000f000031
noncomputable def c796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c033ffbffef3f80fe33f83fe30fbffdf0c83fd33f7cfd3ff7c3e
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c796t⟩
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tl.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tr.values = true := by
  decide +kernel
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 171980767
noncomputable def c797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1f0f00310000c0030f3031
noncomputable def c797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c3f8cfef3fbc3ec0f7c3230f80fe
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c797t⟩
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tl.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tr.values = true := by
  decide +kernel
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 427980767
noncomputable def c798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc0303f8c3ef0f8cfe00f403103c4c3c0000c00f0f3c32
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c798t⟩
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  decide +kernel
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 491980767
noncomputable def c799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd33f4c3d0fc403df0f4ffc00c4c3c0000c0033f00f1
noncomputable def c799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef00c3fe33fbcfe3ff8c3ef0fbffd0ff4ffdf0c80fe
noncomputable def c799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c799tl c799tr
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c799t⟩
theorem c799tl_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tl.values = true := by
  decide +kernel
theorem c799tr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tr.values = true := by
  decide +kernel
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c799tl c799tr (by decide +kernel) c799tl_closed c799tr_closed
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 747980767
noncomputable def c800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f4cfd30f43f100f7c3d00c4cfc3ff3c000000c0030f00f1
noncomputable def c800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef0cc3fe33fbcfe3ff8c3ef0fbffd0ff4ffdf0c80fe
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c800t⟩
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tl.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tr.values = true := by
  decide +kernel
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 811980767
noncomputable def c801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f40fd00f40f10fc4c3d00c4cfc3ff3c000000c0030f3c31
noncomputable def c801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc330ff8cfef3f8ffef0fbc3230f8ffdf3f43fdfff40fe
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c801t⟩
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tl.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tr.values = true := by
  decide +kernel
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 1067980767
noncomputable def c802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3200c40f100f4cfc0000c0030f3cfc
noncomputable def c802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefffbcfef0f80fe33f83fe
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c802t⟩
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tl.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tr.values = true := by
  decide +kernel
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 1131980767
noncomputable def c803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd0fc403d33f4ffc00c4c3c0000c0033f00f1
noncomputable def c803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0cfcfe0ff8ffef0f80fefff7c3230f8cfe
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c803t⟩
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tl.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tr.values = true := by
  decide +kernel
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 23084780767
noncomputable def c804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f803df0c80310000c0030f00f1
noncomputable def c804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffffe33fc3fe03f8cfef3f8ffe
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c804t⟩
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tl.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tr.values = true := by
  decide +kernel
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 1326380767
noncomputable def c805tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f00fc03c0000030003003300
noncomputable def c805tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4f3c33f0c3c3303cc0c0f333c
noncomputable def c805tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12480) c805tll c805tlr
noncomputable def c805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c30f3c3c3fe33080fe303cf3d30f433d0fc43313cc40f100f40fd
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c805t⟩
theorem c805tll_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tll.values = true := by
  decide +kernel
theorem c805tlr_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tlr.values = true := by
  decide +kernel
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12480) c805tll c805tlr (by decide +kernel) c805tll_closed c805tlr_closed
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tr.values = true := by
  decide +kernel
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 3885100767
noncomputable def c806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c7c3c0000c0030f0031
noncomputable def c806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33fbcfe303c0fe00f703dc00b0fe
noncomputable def c806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c806tl c806tr
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c806t⟩
theorem c806tl_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tl.values = true := by
  decide +kernel
theorem c806tr_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tr.values = true := by
  decide +kernel
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c806tl c806tr (by decide +kernel) c806tl_closed c806tr_closed
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 3885260767
noncomputable def c807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c7c3c0000c0030f0031
noncomputable def c807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33fbcfe303c0fe00f703dc00b0fe
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c807t⟩
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tl.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tr.values = true := by
  decide +kernel
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 3885900767
noncomputable def c808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00f700203f80310000c0030f00f1
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c808t⟩
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  decide +kernel
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 3886700767
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c7c3c0000c0030f0031
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33fbcfe303c0fe00f703dc0cb0fe
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 3887500767
noncomputable def c810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf130f0f3c00c4cc00000c003c00fc0
noncomputable def c810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c0fe303f0f20cf7032cccb3f2
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c810t⟩
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tl.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tr.values = true := by
  decide +kernel
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 5228940767
noncomputable def c811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c7c3c0000c0030f0031
noncomputable def c811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3fb003303f0fe00f703d03f8cfe
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c811t⟩
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tl.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tr.values = true := by
  decide +kernel
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 16685100767
noncomputable def c812tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf58002ba100019de4a04000000669500000334a04002ef3b8e400000008a040003779281000a001a2d1ebb80003089d6e0000c22754000010000000000401eb40000100000a0000c2000299bb8e4
noncomputable def c812tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7ae6033775675980cddd55cebbcef336b3a99bbccd03d7bcef336b3aef3bccd03d666ef33400019bbcbd0001bcef2f4007b779dadacea000ae8400780cddad001f9de76b573a99bbccd
noncomputable def c812tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1596251450273) c812tll c812tlr
noncomputable def c812trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b3a80cd9ee03d603367b973a80cd9ee5cea0001068000677179603d6000106ab3a800041a00000345e5973a80066ddacea0019b76759e779dd59d66dde7755eb9e779dd503d60019b740003771796
noncomputable def c812trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7ae7bceeb9e759ef3bae77ae666eeb9c00799bb5c7001fbced71e75999bbae79d66001aadeb3ae7799ee7ae6001aadc0f5e7799ee5ceadde67bab3ab7799ee5ceb9de67b800780065c7
noncomputable def c812tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65959074286) c812trl c812trr
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2111437250005) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1bceccdde7796ef203340030000), (unpackWindows 7 3 5 0x159d573aceb37ae6003c0f58000), c812t⟩
theorem c812tll_closed : every (GhostNGram.checkLocal c812M c812S 2) c812tll.values = true := by
  decide +kernel
theorem c812tlr_closed : every (GhostNGram.checkLocal c812M c812S 2) c812tlr.values = true := by
  decide +kernel
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 2) c812tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1596251450273) c812tll c812tlr (by decide +kernel) c812tll_closed c812tlr_closed
theorem c812trl_closed : every (GhostNGram.checkLocal c812M c812S 2) c812trl.values = true := by
  decide +kernel
theorem c812trr_closed : every (GhostNGram.checkLocal c812M c812S 2) c812trr.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 2) c812tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65959074286) c812trl c812trr (by decide +kernel) c812trl_closed c812trr_closed
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 2) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2111437250005) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 16685260767
noncomputable def c813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c7c3c0000c0030f0031
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfe30fc0fe00f703df00b0fe
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c813t⟩
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tl.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 16685900767
noncomputable def c814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f7c0203f80310000c0030f00f1
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c814t⟩
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  decide +kernel
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part047
