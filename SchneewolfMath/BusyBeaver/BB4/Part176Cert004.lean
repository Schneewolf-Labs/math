import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c351M : Machine 4 := unpackMachine4 20711365397
noncomputable def c351tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x157785e13005580002815cf7785e0d173dd217834db77785e0d0055d21784c5cf600520d000042eeca0db7600520d00001a178140000000060005580068140001785e0536ddd217834
noncomputable def c351tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x173dd2176c1db77785db0573d9a176c15cf60051b076dd9a176c1db77485db076dd80066c15cf60019b04055d2179b900017764a040559a179b90157785e6e76dd80146c1
noncomputable def c351tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c351tll c351tlr
noncomputable def c351trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6eda0a4377a7b68290dde9eda034377a7b68000a526eda0343778ab980d0dde0011785dd080041a177420011485dd09bb68000a1a2aca0000c08002800058e9eda0002869bb68000a52
noncomputable def c351trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x27b6c2f0bef2ae70bc2fbcab98290bef6eda0a42fbe7b68290bef6edb0bc2fbc00042f0403000a0342ebcab9c2f0dde6edb0bc377a7b6c2f0dde000b0bb9798002c2f0baf
noncomputable def c351tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736992234974) c351trl c351trr
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1597155407553) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f0bd217342e0052178029001a10bb80030000), (unpackWindows 8 3 5 0x5cf7b6ecab9cf6d6eda02ac0028000), c351t⟩
theorem c351tll_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tll.values = true := by
  decide +kernel
theorem c351tlr_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tlr.values = true := by
  decide +kernel
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c351tll c351tlr (by decide +kernel) c351tll_closed c351tlr_closed
theorem c351trl_closed : every (GhostNGram.checkLocal c351M c351S 2) c351trl.values = true := by
  decide +kernel
theorem c351trr_closed : every (GhostNGram.checkLocal c351M c351S 2) c351trr.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736992234974) c351trl c351trr (by decide +kernel) c351trl_closed c351trr_closed
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 2) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1597155407553) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 20903365397
noncomputable def c352tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33100330f0313f0c4fc0c000c00c303c030f30c
noncomputable def c352tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f0f0f803030c0fff0c2fc00bfc02fcc08303e
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c352t⟩
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tl.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tr.values = true := by
  decide +kernel
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 2) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 20967365397
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf331003c40c31000c4f0313f0c4fc0c3cc30f00c000c0000c0303000cc
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc3c3f0f0f8000300c0ff302fc30bfc02fc0083c020cc08303e
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 2) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 21031365397
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13c0c4fc313ccc4f30c000c0f00c3f03000cc
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f0f0f803030c0fff0c20300bfc02fcc08303e
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 2) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 21095365397
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc008fc313ccc400f13cc3000cc000c0f00c3f030f031
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f0300c03030c0fc3c3efcc0bf0c20c0f80003
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261122) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 2) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261122) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 21351365397
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf10c008fc3100330f0313ccc4fc0c00c30f00c000c0000c03030f30c
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f0f0fc0c330f0f8003300ccc30c2fc30833020f00bfc02fcc08303e
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 2) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 21607365397
noncomputable def c357tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5acdd3734ab6f374dcd005ac1d3734ab6f074dcd2edbc1d37340001374dc52adb80107340000000060005580067140000674dc52edb8010734
noncomputable def c357tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2edb99d36b9016b074dae6edb80106b9016a674dae6adb99d36b9ab6e0019ae6edb80066b901560000a04000000328100013724a06adb80106b9
noncomputable def c357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3220099118900) c357tll c357tlr
noncomputable def c357trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb5680cebce6dda033af39b76800081a000ae9baa99b768000842bb6f374dae4ab28000302bb6f074dae405acdd36b9ab6f374dae4002800058e
noncomputable def c357trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6ddae9ba77cb56820e9df6dda083a77cb56ba6e9df0000e9b920c00280ce9af6dda083af38b56ba6ebce6ddae9baf38002ba6e9d7
noncomputable def c357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 779136068558) c357trl c357trr
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2945208628921) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4dd383a6674c0083a6e041c03380030000), (unpackWindows 8 3 5 0xbb6f56dc05ab6ed2d5a02ac0028000), c357t⟩
theorem c357tll_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tll.values = true := by
  decide +kernel
theorem c357tlr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tlr.values = true := by
  decide +kernel
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3220099118900) c357tll c357tlr (by decide +kernel) c357tll_closed c357tlr_closed
theorem c357trl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357trl.values = true := by
  decide +kernel
theorem c357trr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357trr.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 779136068558) c357trl c357trr (by decide +kernel) c357trl_closed c357trr_closed
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 2) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2945208628921) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 21671365397
noncomputable def c358tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2edcd5d5734cb735755cd32dcc9d57345c6f2755cd2edcc9d57345c6f5755cd000055d5714bb720049cd0055800671400000000600000392618000006755c532dc8012734
noncomputable def c358tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcb726755ae571bc9d56b9cb720049ae571b99d56b9bb726755ae6edc80066b9cb720019ae400024c328101560000a04000000328101575726266edc80126b9
noncomputable def c358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23041234756) c358tll c358tlr
noncomputable def c358trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6e5a000252a37680cecd6000ae499639b96800091a2ae2eabae98ab2800030200015724c0aedcd5d56b9cb732755ae571bd5d56b9cb735755ae4002800058e
noncomputable def c358trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8ddaeabab9db96baaeae72ae2eabab7e376824eae76e5a093ab9c0003aae483000a033aabe376baaecd68dda093b359b96824ecd66e5aeabb358002baaeaaf
noncomputable def c358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1895826255062) c358trl c358trr
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3220363368121) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x157564ea99d50024eab812700ceab92e4980030000), (unpackWindows 9 3 5 0x65b9bb72b8dcab8b72d8dda02ac0028000), c358t⟩
theorem c358tll_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tll.values = true := by
  decide +kernel
theorem c358tlr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tlr.values = true := by
  decide +kernel
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23041234756) c358tll c358tlr (by decide +kernel) c358tll_closed c358tlr_closed
theorem c358trl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358trl.values = true := by
  decide +kernel
theorem c358trr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358trr.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1895826255062) c358trl c358trr (by decide +kernel) c358trl_closed c358trr_closed
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 2) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3220363368121) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 21735365397
noncomputable def c359t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc303f00ccc0cf300fcc00f1fc00800cc000c0f00c3c0c4303e
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c359t⟩
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 2) c359t.values = true := by
  decide +kernel
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 21799389397
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370f133c7cf130c7c3100c0c0cf0300f1
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc03fc0fcc3fc0f8c3ef337c0200fbc3e
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 21799397397
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334cf1f3c7c3100c0c0cf0300f1
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff03f30ffc3ef337c0230f803f
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 21799413397
noncomputable def c362tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6dc32810000ec44a0533eb37662c01520000a040000003281000acdbb09005eb37462c00000000600000336e1800152001985133e801662c
noncomputable def c362tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5eb36e5e12a4a0000c08054d19b9b90153666e6e4054d99b74d4cfa00596c533eb3765b10001466dc5533e80065b14cfacdd16c4054999b9b9
noncomputable def c362tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 26851093) c362tll c362tlr
noncomputable def c362trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x27d58000b5a9f56666ed6a7d5999bb529f57466ed4a7d5d99bb522f57466e8e8bd5d99ba3a000acdb923a7d58000b1a2f56666e8e8002edd8ec6
noncomputable def c362trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a67bb337dc00280ccda7000bba337dca9982ccdf72a660b33bb8a99eecceee9f57666ed68a9980cceee2a67ba33bb80006dd8897
noncomputable def c362tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2737456135002) c362trl c362trr
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2ccdd19b3337b7619bb001666e8cdbb76602ccdd1803300030000), (unpackWindows 6 3 5 0x133e80bd2a6602a40028000), c362t⟩
theorem c362tll_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tll.values = true := by
  decide +kernel
theorem c362tlr_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tlr.values = true := by
  decide +kernel
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 26851093) c362tll c362tlr (by decide +kernel) c362tll_closed c362tlr_closed
theorem c362trl_closed : every (GhostNGram.checkLocal c362M c362S 2) c362trl.values = true := by
  decide +kernel
theorem c362trr_closed : every (GhostNGram.checkLocal c362M c362S 2) c362trr.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2737456135002) c362trl c362trr (by decide +kernel) c362trl_closed c362trr_closed
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 2) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 21799429397
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x334ccd03c4cf1f3c7f0cf0c7c0c00c0c0c3c33f31
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f3cfbf3e00fcc3ef0fbf02f008302f30833e
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 21799453397
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fcc3ef3f7c0200fc0f103f7c0c00c0c0cf0c4cfd
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 21799461397
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3ff008cfdf3f4c3ef0f40f130f7c0c00c0c0cf0c40fd
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 21799469397
noncomputable def c366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff0fbc0230f803f33f40f103f7c0c00c0c0cf0c7cfd
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c366t⟩
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  decide +kernel
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 21799477397
noncomputable def c367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fcc3ef3f7c0200fc0f103f7c0c00c0c0cf0c4cfd
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c367t⟩
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  decide +kernel
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 21799501397
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3d03f4cfdf0c40f100c0c0cf0303f1
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3ff803f30fcc3e3ff7ffdf008cfe
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 21799509397
noncomputable def c369tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7f0cf0c7c0c00c03303030f0c
noncomputable def c369tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f7f3df3c7ff1f0f40fd
noncomputable def c369tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c369tll c369tlr
noncomputable def c369trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0f83c2f00bf02f30bfc2
noncomputable def c369trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcffe33fbcfe0ffbffe
noncomputable def c369tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c369trl c369trr
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c369t⟩
theorem c369tll_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tll.values = true := by
  decide +kernel
theorem c369tlr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tlr.values = true := by
  decide +kernel
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c369tll c369tlr (by decide +kernel) c369tll_closed c369tlr_closed
theorem c369trl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369trl.values = true := by
  decide +kernel
theorem c369trr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369trr.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c369trl c369trr (by decide +kernel) c369trl_closed c369trr_closed
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 23079373397
noncomputable def c370tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0cf03333000c30300cc30f0
noncomputable def c370tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034ff1ffc4cf1f0c7f3103c7cf1
noncomputable def c370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c370tll c370tlr
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fccfefcf80fef3fbc3ef308c3efc08f0dfc37c020308f3e
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c370t⟩
theorem c370tll_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tll.values = true := by
  decide +kernel
theorem c370tlr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tlr.values = true := by
  decide +kernel
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c370tll c370tlr (by decide +kernel) c370tll_closed c370tlr_closed
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 23079389397
noncomputable def c371tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1490000050114944068c5620525185a3158825e24e85a3990978900068e6401e24e85a399000110063158825994e85a38b000053a159c2425994001a38b000003a1583000000000000c000000713183000052400063850078900068e64
noncomputable def c371tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x525185a3a28500044018e8a14525101a3a28500525a3a16564000018c55e4500525a315791496653a158b7125994001a2ce497890006993125e24e85a64c4014959c4d919000013183140400008560c50101e24000664c496653a168b39
noncomputable def c371tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c371tll c371tlr
noncomputable def c371trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x14968e851661497a168c2559994b68e85a5a00078018c255894623a168c3a14966159c9538525e01a3095601188000630e8000018e85116789640000686800057131890e000016713180800050000090e00014e8562438946200068c3a
noncomputable def c371trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x525985a3a1971497a168e849c525901a3a19714978068e849c00050063a12700078068e849c001e85a3a12714966168e9618014968e8567a14964068e9619e25968e85a6a78964000069a9994b68e85a6a00001a3a159e8000085671317
noncomputable def c371tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 450022378314346) c371trl c371trr
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90456306222594) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 6 0x1a3a185670e85a00068e85659c4e168e01a38018e85a30068c00631c4c6000180000), (unpackWindows 11 3 6 0x966514978001e14964525100044978901e240149000140000), c371t⟩
theorem c371tll_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tll.values = true := by
  decide +kernel
theorem c371tlr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tlr.values = true := by
  decide +kernel
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c371tll c371tlr (by decide +kernel) c371tll_closed c371tlr_closed
theorem c371trl_closed : every (GhostNGram.checkLocal c371M c371S 2) c371trl.values = true := by
  decide +kernel
theorem c371trr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371trr.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 450022378314346) c371trl c371trr (by decide +kernel) c371trl_closed c371trr_closed
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 2) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90456306222594) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 23079429397
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0d3037c0d03c4f31fcc7cf130c4f0cfc30c0c00c0330f033c31
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f33fbf3e03fbcfef0f803e30f80c2f00bf02f308f3e
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 23079437397
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c37f0d30340f1f3c7c0df0c4f0cfc30c0c00c0330f033f31
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcfe03f8cfe00ffc3e3cfbcc2fc080c230fbf3e
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 23079453397
noncomputable def c374tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c3033c0c3c33f3000c3c300cc3cf0
noncomputable def c374tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0f4f3dfcf7cf1f0c7f3103c4c3d
noncomputable def c374tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c374tll c374tlr
noncomputable def c374trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ef308c3ef0fbf023ff7ffdf0080c2
noncomputable def c374trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cfc03f03f8cfef3f8c3f
noncomputable def c374tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c374trl c374trr
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c374t⟩
theorem c374tll_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tll.values = true := by
  decide +kernel
theorem c374tlr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tlr.values = true := by
  decide +kernel
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c374tll c374tlr (by decide +kernel) c374tll_closed c374tlr_closed
theorem c374trl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374trl.values = true := by
  decide +kernel
theorem c374trr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374trr.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c374trl c374trr (by decide +kernel) c374trl_closed c374trr_closed
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 23079461397
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf7f3d30f40f1f3c7c3df0c4f0cfc30c0c00c0330f033f31
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcfe03f8cfe00ffc3e3cfbcc2fc080c230fbf3e
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 23079469397
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf7f3d30f40f1f3c7c3df0c4f0cfc30c0c00c0330f033f31
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcfe03f8cfe00ffc3e3cfbcc2fc080c230fbf3e
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 23079501397
noncomputable def c377tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fc33c31fcc7c0c00c03303030f0c
noncomputable def c377tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdfcf40fd33f7c3d0fc7ff130f4f3d
noncomputable def c377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c377tll c377tlr
noncomputable def c377trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef30bfc230fbf023ff7ffdf0080c2
noncomputable def c377trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffff803f30ffcfefcf80fe33f8ffe
noncomputable def c377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c377trl c377trr
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c377t⟩
theorem c377tll_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tll.values = true := by
  decide +kernel
theorem c377tlr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tlr.values = true := by
  decide +kernel
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c377tll c377tlr (by decide +kernel) c377tll_closed c377tlr_closed
theorem c377trl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377trl.values = true := by
  decide +kernel
theorem c377trr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377trr.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c377trl c377trr (by decide +kernel) c377trl_closed c377trr_closed
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 23079509397
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf7f3d30f40f1f3c7c3df0c4f0cfc30c0c00c0330f033f31
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcfe03f8cfe00ffc3e3cfbcc2fc080c230fbf3e
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 23079517397
noncomputable def c379tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1ffc7c31fcc40f1f030f0c00c03303033f0c
noncomputable def c379tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30bffdf00bf0233f7cfdf0f4f3dfcf4ffd
noncomputable def c379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c379tll c379tlr
noncomputable def c379trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff80fe33fbcfef0f8f3e0f0bfc230fbf3e
noncomputable def c379trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fffff803f30fccff
noncomputable def c379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c379trl c379trr
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c379t⟩
theorem c379tll_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tll.values = true := by
  decide +kernel
theorem c379tlr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tlr.values = true := by
  decide +kernel
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c379tll c379tlr (by decide +kernel) c379tll_closed c379tlr_closed
theorem c379trl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379trl.values = true := by
  decide +kernel
theorem c379trr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379trr.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c379trl c379trr (by decide +kernel) c379trl_closed c379trr_closed
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 24807365397
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf10c0080f313c0c4fc313fcc40f0c3fc30f00c000c0000c3f0300031
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f003fc03c30000c0c030c0fff3c20c0fbff020f00bfc020cf083c3e
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0xf0c0), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 2) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 24871365397
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc008fc313fcc400f13f030ff0c000c00c303c030f031
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff00f0c303f0f0fc303e03c0bff02fcf083c3e
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261122) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0xf0c0), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 2) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261122) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 25063365397
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1fc008fc310c330f0313ccc4fc0c0cc30f00c000c0300c0f030f30c
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f003fc0c3f000fc303f0f0fc00f3033cc303efcc0bf0c20f0f803f3
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261122) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 2) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261122) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 20519397437
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3cd3c33433cd003c4f03c3c0c40ff10ffc0f3f003fc0f0f0000c3f0300cfc0fff0
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfff03ffccfff30fffc0ff00fffc3fff00fc33fe0fffbf0020ff34ffcd0c0f8c0ff
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 2) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176
