import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
noncomputable def c2272M : Machine 4 := unpackMachine4 2199115217
noncomputable def c2272tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x32016dda81ad6b5f86dda85ad6b5f86dda80006b5f8049a85ad7eae86dda8000035f86dda800d6b5f8049a800d7eae8000dc5afda7e0049a80007eae8000dc00fda7e00000000000180019a8000001806dda800000180000dc1afda7e0049a81ad7eae8
noncomputable def c2272tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x64302000061fb4ff71000065fb4ff71000cd1afdac5d00000f57da849000cd00fdac5d000cd5afdac5d0024d1afd5f21336ed5ad6bf210024d00fd5f21336ed00d6bf21000cd00003f21336ed00003f21336ed0006bf21336ed1ad6bf210024d5afd5f21
noncomputable def c2272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 16623641) c2272tll c2272tlr
noncomputable def c2272trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x24d1afda43f000065fb58e370024d00fda43f0000600003693000cd0000040f336ed0000040f000061fb58e37000121fabed36019b71ad7ed36019b75ad7ed36019b70007ed3600000afb5030200000f69fe91a000060007ed36019b700d7ed36000125fabed36
noncomputable def c2272trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x19b75afd56fb019b700fd56fb019b71afd56fb000121fb4f6fb000cd5fabebeb019b7000036fb000125fb4f6fb000cd0007ebeb336ed1ad7e457336ed5ad7e457336ed0007e4570000600fda6c300006f57da6c3336ed00d7e457000cd1fabebeb
noncomputable def c2272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2531262309439) c2272trl c2272trr
noncomputable def c2272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 531956482) c2272tl c2272tr
noncomputable def c2272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 4 5 0x5fabe1fabe5ad7e1ad7e00d7e0007ef57da5afda1afda00fda5afd51afd500fd55fb4f1fb4f5ad6b1ad6b00d6b0006b0000300000), (unpackWindows 7 4 5 0x19b700012336ed0024d000cd0000600000), c2272t⟩
theorem c2272tll_closed : every (GhostNGram.checkLocal c2272M c2272S 3) c2272tll.values = true := by
  decide +kernel
theorem c2272tlr_closed : every (GhostNGram.checkLocal c2272M c2272S 3) c2272tlr.values = true := by
  decide +kernel
theorem c2272tl_closed : every (GhostNGram.checkLocal c2272M c2272S 3) c2272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 16623641) c2272tll c2272tlr (by decide +kernel) c2272tll_closed c2272tlr_closed
theorem c2272trl_closed : every (GhostNGram.checkLocal c2272M c2272S 3) c2272trl.values = true := by
  decide +kernel
theorem c2272trr_closed : every (GhostNGram.checkLocal c2272M c2272S 3) c2272trr.values = true := by
  decide +kernel
theorem c2272tr_closed : every (GhostNGram.checkLocal c2272M c2272S 3) c2272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2531262309439) c2272trl c2272trr (by decide +kernel) c2272trl_closed c2272trr_closed
theorem c2272t_closed : every (GhostNGram.checkLocal c2272M c2272S 3) c2272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 531956482) c2272tl c2272tr (by decide +kernel) c2272tl_closed c2272tr_closed
noncomputable def c2272 : VerifiedNonhalting4 := ⟨c2272M,
  GhostNGram.check_neverHalts c2272M c2272S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2272t_closed)⟩
noncomputable def c2273M : Machine 4 := unpackMachine4 2199139217
noncomputable def c2273tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5cd6000f084003420caad0196000f0856b58003c219ad6000f084000000320100010831c656b4000018000000000600cb400001809ad000006000000f16719
noncomputable def c2273tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26b58f16aad5cd63c5aab5735e20caad32e78832ab56b58f16aad000d8832ab56b5e20caad9ad70832ab5735c20caad32e70832ab66b5e20caad
noncomputable def c2273tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1560618781357) c2273tlll c2273tllr
noncomputable def c2273tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1aa3c420c4cba8f108315aeb88420c66bae2108315ceb88420c573ac21083101ab88420c56bac21083101ab08420c4cbac2108319aeb08420c4cbae210831
noncomputable def c2273tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6430200010638c096ba80788599aea01e216573a807885901978832b340658f16acd9aea3c420c573a8f1083101970832b34cba8078859
noncomputable def c2273tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1561907497009) c2273tlrl c2273tlrr
noncomputable def c2273tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 874444319405) c2273tll c2273tlr
noncomputable def c2273trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x32e7084195800362106565ad7084195a6b5c2106565cd70841958cb98078b2e000d084195a6b58078b2e000c01e2cb96b58078b2e5cd601e2cb8065c210656
noncomputable def c2273trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x65800040f5ad6000103e6b58f106565cd63c41958cb98f1065632e788419580658f106565ad7884195a6b5e2106565cd788419596b58f10656
noncomputable def c2273trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27349026390) c2273trll c2273trlr
noncomputable def c2273trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9ad7884170d735e2105c35cd7084170ccb9c2105c35ad7884170c0030f165bb5ad7084170c065e2109b3000c000d64c065c2109b3000d08316ee6b5c2105c3
noncomputable def c2273trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26b580035e332e6000d78d73580785c3019601e276d6b580035e332e63c4170d6b580785c35ad63c4170e6b58f105c35cd63c4170e6b580785c3
noncomputable def c2273trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 874531325379) c2273trrl c2273trrr
noncomputable def c2273tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594909262863) c2273trl c2273trr
noncomputable def c2273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 103604994) c2273tl c2273tr
noncomputable def c2273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xf03c587886210842108300018000), (unpackWindows 7 3 5 0x65cd735cd6b5ad6032c0030000), c2273t⟩
theorem c2273tlll_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273tlll.values = true := by
  decide +kernel
theorem c2273tllr_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273tllr.values = true := by
  decide +kernel
theorem c2273tll_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1560618781357) c2273tlll c2273tllr (by decide +kernel) c2273tlll_closed c2273tllr_closed
theorem c2273tlrl_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273tlrl.values = true := by
  decide +kernel
theorem c2273tlrr_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273tlrr.values = true := by
  decide +kernel
theorem c2273tlr_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1561907497009) c2273tlrl c2273tlrr (by decide +kernel) c2273tlrl_closed c2273tlrr_closed
theorem c2273tl_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 874444319405) c2273tll c2273tlr (by decide +kernel) c2273tll_closed c2273tlr_closed
theorem c2273trll_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273trll.values = true := by
  decide +kernel
theorem c2273trlr_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273trlr.values = true := by
  decide +kernel
theorem c2273trl_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27349026390) c2273trll c2273trlr (by decide +kernel) c2273trll_closed c2273trlr_closed
theorem c2273trrl_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273trrl.values = true := by
  decide +kernel
theorem c2273trrr_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273trrr.values = true := by
  decide +kernel
theorem c2273trr_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 874531325379) c2273trrl c2273trrr (by decide +kernel) c2273trrl_closed c2273trrr_closed
theorem c2273tr_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594909262863) c2273trl c2273trr (by decide +kernel) c2273trl_closed c2273trr_closed
theorem c2273t_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 103604994) c2273tl c2273tr (by decide +kernel) c2273tl_closed c2273tr_closed
noncomputable def c2273 : VerifiedNonhalting4 := ⟨c2273M,
  GhostNGram.check_neverHalts c2273M c2273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2273t_closed)⟩
noncomputable def c2274M : Machine 4 := unpackMachine4 2199147217
noncomputable def c2274tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c59c6400031cc71900016731c666b4000018000000000600cb4000018082d000006000000003201
noncomputable def c2274tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x32e6c732ab615831ccaad9d60c732ab4d5831ccaadac16000f0857358003c21000cc732ab575831ccaad
noncomputable def c2274tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27246214177) c2274tllll c2274tlllr
noncomputable def c2274tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x82e76732ab675859ccaad32e76732ab575859ccaad9ae6c732ab400359ccaad35616732ab615859ccaad
noncomputable def c2274tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x32eb6731d0573ab1cc74101ab6731d066bab1cc74101aac731d04cbab1cc74182eac731d06b0ab1cc741
noncomputable def c2274tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661229054637) c2274tllrl c2274tllrr
noncomputable def c2274tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2248870251181) c2274tlll c2274tllr
noncomputable def c2274tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xac2a3c59d060ba8f167419aea3c59d0406a8f167419aeb6731d06b0ad9cc7415ceb6731d04cba8f16741
noncomputable def c2274tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xac163c5ab35735d9ccacd01963c5ab34065d9ccacd0196c732b36b05b1ccacd5cd6c732b36b05d9ccacd
noncomputable def c2274tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1596267259713) c2274tlrll c2274tlrlr
noncomputable def c2274tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9d6001e2cb97580078b2e856001e2cb80030078b2e00000190c08000398e30200018b38c08d580078b2e
noncomputable def c2274tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5ceae63a0ca6bab98e832ac2ae63a0c8cbab98e83282e601e2cba6b98078b2e01aae63a0ca0bab98e832
noncomputable def c2274tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 874428992302) c2274tlrrl c2274tlrrr
noncomputable def c2274tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594925083341) c2274tlrl c2274tlrr
noncomputable def c2274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2249180628801) c2274tll c2274tlr
noncomputable def c2274trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xac16e639958003398e6560196e63995ab0ae2ce83232eb8b3a0ca0bae2ce8329aeb8b3a0c973ae2ce832
noncomputable def c2274trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd8b3995a0b9b98e6569ae6e63995a758398e6563560e639959758398e6568560e639958cb9b98e656
noncomputable def c2274trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594969613910) c2274trlll c2274trllr
noncomputable def c2274trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x82e78b3995a75862ce65632e78b3995975862ce656ac178b39959735e2ce65635618b3995a15862ce656
noncomputable def c2274trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x196e63a6cd735800040f000c000d64c065800040f32ea01e216a0ba807885a9aea01e216ab05800040f
noncomputable def c2274trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661238498902) c2274trlrl c2274trlrr
noncomputable def c2274trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27349804630) c2274trll c2274trlr
noncomputable def c2274trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8560c7316ecd5831cc5bb5d60c7316ed735e2ce9b35cd6e63a6cc065e2ce9b3ac178b3a6cc00331cc5bb
noncomputable def c2274trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9d6167316ed75859cc5bb856167316ec00359cc5bb32e6c7316ee0b9b1cc5bb9ae6c7316ecd5859cc5bb
noncomputable def c2274trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2703734130107) c2274trrll c2274trrlr
noncomputable def c2274trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x32e63c596ee1580f165bb9d603c596ecd580f165bb82e767316ee6b9d9cc5bb000c3c596ed7580f165bb
noncomputable def c2274trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9ae6000d78ccb980035e382e6000d78d73580789db9ae63c596ec06580789dbac1601e276d75800035e3
noncomputable def c2274trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2248833852859) c2274trrrl c2274trrrr
noncomputable def c2274trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 874522658235) c2274trrl c2274trrr
noncomputable def c2274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2956474247603) c2274trl c2274trr
noncomputable def c2274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28691982386) c2274tl c2274tr
noncomputable def c2274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xf03c5b167398eb398c7300018000), (unpackWindows 18 3 5 0x173ad6159aeb05d4cba80d59ae705cccb9ceb08560bac0d582e6bac16032c0030000), c2274t⟩
theorem c2274tllll_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tllll.values = true := by
  decide +kernel
theorem c2274tlllr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tlllr.values = true := by
  decide +kernel
theorem c2274tlll_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27246214177) c2274tllll c2274tlllr (by decide +kernel) c2274tllll_closed c2274tlllr_closed
theorem c2274tllrl_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tllrl.values = true := by
  decide +kernel
theorem c2274tllrr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tllrr.values = true := by
  decide +kernel
theorem c2274tllr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661229054637) c2274tllrl c2274tllrr (by decide +kernel) c2274tllrl_closed c2274tllrr_closed
theorem c2274tll_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2248870251181) c2274tlll c2274tllr (by decide +kernel) c2274tlll_closed c2274tllr_closed
theorem c2274tlrll_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tlrll.values = true := by
  decide +kernel
theorem c2274tlrlr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tlrlr.values = true := by
  decide +kernel
theorem c2274tlrl_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1596267259713) c2274tlrll c2274tlrlr (by decide +kernel) c2274tlrll_closed c2274tlrlr_closed
theorem c2274tlrrl_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tlrrl.values = true := by
  decide +kernel
theorem c2274tlrrr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tlrrr.values = true := by
  decide +kernel
theorem c2274tlrr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 874428992302) c2274tlrrl c2274tlrrr (by decide +kernel) c2274tlrrl_closed c2274tlrrr_closed
theorem c2274tlr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594925083341) c2274tlrl c2274tlrr (by decide +kernel) c2274tlrl_closed c2274tlrr_closed
theorem c2274tl_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2249180628801) c2274tll c2274tlr (by decide +kernel) c2274tll_closed c2274tlr_closed
theorem c2274trlll_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274trlll.values = true := by
  decide +kernel
theorem c2274trllr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274trllr.values = true := by
  decide +kernel
theorem c2274trll_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594969613910) c2274trlll c2274trllr (by decide +kernel) c2274trlll_closed c2274trllr_closed
theorem c2274trlrl_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274trlrl.values = true := by
  decide +kernel
theorem c2274trlrr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274trlrr.values = true := by
  decide +kernel
theorem c2274trlr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661238498902) c2274trlrl c2274trlrr (by decide +kernel) c2274trlrl_closed c2274trlrr_closed
theorem c2274trl_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27349804630) c2274trll c2274trlr (by decide +kernel) c2274trll_closed c2274trlr_closed
theorem c2274trrll_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274trrll.values = true := by
  decide +kernel
theorem c2274trrlr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274trrlr.values = true := by
  decide +kernel
theorem c2274trrl_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2703734130107) c2274trrll c2274trrlr (by decide +kernel) c2274trrll_closed c2274trrlr_closed
theorem c2274trrrl_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274trrrl.values = true := by
  decide +kernel
theorem c2274trrrr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274trrrr.values = true := by
  decide +kernel
theorem c2274trrr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2248833852859) c2274trrrl c2274trrrr (by decide +kernel) c2274trrrl_closed c2274trrrr_closed
theorem c2274trr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 874522658235) c2274trrl c2274trrr (by decide +kernel) c2274trrl_closed c2274trrr_closed
theorem c2274tr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2956474247603) c2274trl c2274trr (by decide +kernel) c2274trl_closed c2274trr_closed
theorem c2274t_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28691982386) c2274tl c2274tr (by decide +kernel) c2274tl_closed c2274tr_closed
noncomputable def c2274 : VerifiedNonhalting4 := ⟨c2274M,
  GhostNGram.check_neverHalts c2274M c2274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2274t_closed)⟩
noncomputable def c2275M : Machine 4 := unpackMachine4 2199155217
noncomputable def c2275tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3007492e00000190c08000524c3025c623a4a2f40658e928bd32e23a4a2f63188e928bd5bd6000e8840000e926190196000e885eb4000018000000000600cb400001800000000c8062f58003a21
noncomputable def c2275tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5c5e000d74e31780035d38c6201d1f2ccb880747cb5c6201d1f2ccb780035d3000c3a496ce2f5800040f000c000d64c065800040f5c5e01d24ba317807492e5bd6000103c06580747cb
noncomputable def c2275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 873892104494) c2275tl c2275tr
noncomputable def c2275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe83a480018000), (unpackWindows 11 3 5 0x118c571899718c5eb8bccb7c5eb5bd6032c0030000), c2275t⟩
theorem c2275tl_closed : every (GhostNGram.checkLocal c2275M c2275S 2) c2275tl.values = true := by
  decide +kernel
theorem c2275tr_closed : every (GhostNGram.checkLocal c2275M c2275S 2) c2275tr.values = true := by
  decide +kernel
theorem c2275t_closed : every (GhostNGram.checkLocal c2275M c2275S 2) c2275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 873892104494) c2275tl c2275tr (by decide +kernel) c2275tl_closed c2275tr_closed
noncomputable def c2275 : VerifiedNonhalting4 := ⟨c2275M,
  GhostNGram.check_neverHalts c2275M c2275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2275t_closed)⟩
noncomputable def c2276M : Machine 4 := unpackMachine4 2202243217
noncomputable def c2276tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x31e01ca0b98f7807282e00000190c080000e5061a000c01ca0b8065800392163d6000e485eb4000018000000000600cb400001800000000c805ef58003921
noncomputable def c2276tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1839420f80c78e5083e031f28420f98f7ca1083e7bdf28420f98f7c21083e7bdf08420f8006421083e000108418c80004a10632031f08420f80064a1083e
noncomputable def c2276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128022546478) c2276tll c2276tlr
noncomputable def c2276trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x31f2841f0d8f7ca107c363df0841f0def7c2107c300192841f0c003000359300190841f0d8f5800040f7bde39420f8065800040f7bd6000103c0c7c2107c3
noncomputable def c2276trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x18f780035cb7bde000d72d8f780727c37bde01c9f0c0c780035cb7bde3941f0c00600727c300183941f0c0c78e507c363de3941f0c0c780727c3
noncomputable def c2276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128099739587) c2276trl c2276trr
noncomputable def c2276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1715720226878) c2276tl c2276tr
noncomputable def c2276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x390e50942108400018000), (unpackWindows 9 3 5 0x3def63de063c0063deb63d6032c0030000), c2276t⟩
theorem c2276tll_closed : every (GhostNGram.checkLocal c2276M c2276S 2) c2276tll.values = true := by
  decide +kernel
theorem c2276tlr_closed : every (GhostNGram.checkLocal c2276M c2276S 2) c2276tlr.values = true := by
  decide +kernel
theorem c2276tl_closed : every (GhostNGram.checkLocal c2276M c2276S 2) c2276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128022546478) c2276tll c2276tlr (by decide +kernel) c2276tll_closed c2276tlr_closed
theorem c2276trl_closed : every (GhostNGram.checkLocal c2276M c2276S 2) c2276trl.values = true := by
  decide +kernel
theorem c2276trr_closed : every (GhostNGram.checkLocal c2276M c2276S 2) c2276trr.values = true := by
  decide +kernel
theorem c2276tr_closed : every (GhostNGram.checkLocal c2276M c2276S 2) c2276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128099739587) c2276trl c2276trr (by decide +kernel) c2276trl_closed c2276trr_closed
theorem c2276t_closed : every (GhostNGram.checkLocal c2276M c2276S 2) c2276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1715720226878) c2276tl c2276tr (by decide +kernel) c2276tl_closed c2276tr_closed
noncomputable def c2276 : VerifiedNonhalting4 := ⟨c2276M,
  GhostNGram.check_neverHalts c2276M c2276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2276t_closed)⟩
noncomputable def c2277M : Machine 4 := unpackMachine4 2205443217
noncomputable def c2277tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2af50dad6e8abd4d6b5ba2af500036e80270d6ea76011c35ba9d8abd401b5ba011c007a9d8027036ea762af5000018000000000600cf50000180027001ea76011c0dba9d8
noncomputable def c2277tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4b753d610022dd4f5840048f53d614d5ed6b74a6357b5add2900223d4f586357806dd294d5e36b74a63578003d29019e000f4a53578003d294d5e01b74a63578dadd29
noncomputable def c2277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c2277tll c2277tlr
noncomputable def c2277trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2357800050f000c000de4c0004f56483046ad6eacf80006a7ab46019e000143c09a8dbab3e046a36eacf809a807ab3e0001a9eac98003007ab3e046a01eacf809ab5bab3e
noncomputable def c2277trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x26a3d4dfac09ab7537eb002201eab6c004ea7aadb046a000dfac0088f56c570012dd5b15d357b5ba54f4d5e01e953d3578dba54f00123d5b15c008b756c57
noncomputable def c2277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 16083099) c2277trl c2277trr
noncomputable def c2277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410370) c2277tl c2277tr
noncomputable def c2277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1a9e9add0dba00f4dd4c7a9b5ad1b5a01b40018000), (unpackWindows 9 3 5 0x235026a0046357a6af019e00240030000), c2277t⟩
theorem c2277tll_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tll.values = true := by
  decide +kernel
theorem c2277tlr_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tlr.values = true := by
  decide +kernel
theorem c2277tl_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c2277tll c2277tlr (by decide +kernel) c2277tll_closed c2277tlr_closed
theorem c2277trl_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277trl.values = true := by
  decide +kernel
theorem c2277trr_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277trr.values = true := by
  decide +kernel
theorem c2277tr_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 16083099) c2277trl c2277trr (by decide +kernel) c2277trl_closed c2277trr_closed
theorem c2277t_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410370) c2277tl c2277tr (by decide +kernel) c2277tl_closed c2277tr_closed
noncomputable def c2277 : VerifiedNonhalting4 := ⟨c2277M,
  GhostNGram.check_neverHalts c2277M c2277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2277t_closed)⟩
noncomputable def c2278M : Machine 4 := unpackMachine4 2211859217
noncomputable def c2278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff373cd3f370cd00340cd0f34cc103070c1f3c0030c0c0cf00007cc1
noncomputable def c2278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f03cf0f330cff3e00cfc33ccfbf020cfb302c0083023c08f3e
noncomputable def c2278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2278tl c2278tr
noncomputable def c2278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2278t⟩
theorem c2278tl_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tl.values = true := by
  decide +kernel
theorem c2278tr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tr.values = true := by
  decide +kernel
theorem c2278t_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2278tl c2278tr (by decide +kernel) c2278tl_closed c2278tr_closed
noncomputable def c2278 : VerifiedNonhalting4 := ⟨c2278M,
  GhostNGram.check_neverHalts c2278M c2278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2278t_closed)⟩
noncomputable def c2279M : Machine 4 := unpackMachine4 2211891217
noncomputable def c2279tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc10c30433f033fc03ff00c3c03cf0000c0c03003cc0c3f0
noncomputable def c2279tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c00f3033cc300f00c08033e0ff0403cd03f340f3e
noncomputable def c2279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c2279tl c2279tr
noncomputable def c2279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2279t⟩
theorem c2279tl_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279tl.values = true := by
  decide +kernel
theorem c2279tr_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279tr.values = true := by
  decide +kernel
theorem c2279t_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c2279tl c2279tr (by decide +kernel) c2279tl_closed c2279tr_closed
noncomputable def c2279 : VerifiedNonhalting4 := ⟨c2279M,
  GhostNGram.check_neverHalts c2279M c2279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2279t_closed)⟩
noncomputable def c2280M : Machine 4 := unpackMachine4 2211939217
noncomputable def c2280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f40c13307cc133c3cf000c3030f0c3c01
noncomputable def c2280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3303c33e3cfbf3e0c08c3e0ff4ffdfff7c3e
noncomputable def c2280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2280tl c2280tr
noncomputable def c2280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2280t⟩
theorem c2280tl_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280tl.values = true := by
  decide +kernel
theorem c2280tr_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280tr.values = true := by
  decide +kernel
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2280tl c2280tr (by decide +kernel) c2280tl_closed c2280tr_closed
noncomputable def c2280 : VerifiedNonhalting4 := ⟨c2280M,
  GhostNGram.check_neverHalts c2280M c2280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2280t_closed)⟩
noncomputable def c2281M : Machine 4 := unpackMachine4 2215043217
noncomputable def c2281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c33e03cccc100c30300304302
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2281t⟩
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281t.values = true := by
  decide +kernel
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 2218243217
noncomputable def c2282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3cf00fccf8cc20cf80f3cc08cc10c080c100c3030c304f02
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2282t⟩
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282t.values = true := by
  decide +kernel
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 2221443217
noncomputable def c2283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f33cff3e03cfcf30cfbcc10c080c100c30303304f3e
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2283t⟩
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283t.values = true := by
  decide +kernel
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 2227843257
noncomputable def c2284tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x33d001da5514f40ed58a833d11b562a14f446d58a800003b5626000046d589800000000600cf4000018053d00000600cf40ed58a8
noncomputable def c2284tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1e890003659429e000ec84067dab1b21429f6ac6c840005ab120133d158da5514f456369540000000c8040678003b21
noncomputable def c2284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1439888271700) c2284tll c2284tlr
noncomputable def c2284trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x53d158b1528cf4006c54a53d001b1528cf4562c54a7a1401daaf80035636abe00000190c080005624302000c01daaf9e855636abe
noncomputable def c2284trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10a7c6d5447019e3b5511d0a78ed5447019f1b5511de8500037b3429e000103c0030003793000d6ac5e4de855ab17b3
noncomputable def c2284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27783070735) c2284trl c2284trr
noncomputable def c2284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2098455058009) c2284tl c2284tr
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x158d803b46d51dab6ac40018000), (unpackWindows 7 3 5 0x853c067bd0a53d067a00030000), c2284t⟩
theorem c2284tll_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284tll.values = true := by
  decide +kernel
theorem c2284tlr_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284tlr.values = true := by
  decide +kernel
theorem c2284tl_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1439888271700) c2284tll c2284tlr (by decide +kernel) c2284tll_closed c2284tlr_closed
theorem c2284trl_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284trl.values = true := by
  decide +kernel
theorem c2284trr_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284trr.values = true := by
  decide +kernel
theorem c2284tr_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27783070735) c2284trl c2284trr (by decide +kernel) c2284trl_closed c2284trr_closed
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2098455058009) c2284tl c2284tr (by decide +kernel) c2284tl_closed c2284tr_closed
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 2227843277
noncomputable def c2285tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x190c08cf462f1551d3d18bc55440678003c2100018bc48051460003c21a49e000f0874f40078a5c7a283c5e320cf40078a5c93d000006000000000180a3100000600cf4000018000003c5e2600000003201
noncomputable def c2285tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4524000df8c0678f174477e9e3c5d11ccfd62f17ab000c000de4c00362f1793d3f58bc5eac067800040f7a28000d989146000040f000c01e2ef8067de2ad227e9f78ab489e8a0078932452401e2efa927800040f
noncomputable def c2285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98714370) c2285tl c2285tr
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x781e2f8bc40018000), (unpackWindows 12 3 5 0xd3f467e9e8a22927e9f493c067a28cd3d067a00030000), c2285t⟩
theorem c2285tl_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285tl.values = true := by
  decide +kernel
theorem c2285tr_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285tr.values = true := by
  decide +kernel
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98714370) c2285tl c2285tr (by decide +kernel) c2285tl_closed c2285tr_closed
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 2227843297
noncomputable def c2286tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3350ba4d700cd40e935c083503a4d7000000e9379800000000600cd40000180835000006000002e93798
noncomputable def c2286tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x441a000e884000526f201019a000e8860d44d7484c335001d21320d4007484c335135d21300000003201
noncomputable def c2286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2255980410304) c2286tll c2286tlr
noncomputable def c2286trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19a000103c0034d749b66a2135d26d800300749b6441b49ae884000006430200013790c09a8800749b6
noncomputable def c2286trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6a2149adb4c066ae9343f6a20000db4d106ae9342f000c000da4c003526f693441a3a4d0bc0668e9343f
noncomputable def c2286tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1169975936015) c2286trl c2286trr
noncomputable def c2286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27601058337) c2286tl c2286tr
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9ae801d17498e93a4df49ac0018000), (unpackWindows 7 3 5 0xd44110680cd835066a00030000), c2286t⟩
theorem c2286tll_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286tll.values = true := by
  decide +kernel
theorem c2286tlr_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286tlr.values = true := by
  decide +kernel
theorem c2286tl_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2255980410304) c2286tll c2286tlr (by decide +kernel) c2286tll_closed c2286tlr_closed
theorem c2286trl_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286trl.values = true := by
  decide +kernel
theorem c2286trr_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286trr.values = true := by
  decide +kernel
theorem c2286tr_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1169975936015) c2286trl c2286trr (by decide +kernel) c2286trl_closed c2286trr_closed
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27601058337) c2286tl c2286tr (by decide +kernel) c2286tl_closed c2286tr_closed
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 2227843357
noncomputable def c2287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3004f01cc330cccf330f0cfc333000c303003c300c
noncomputable def c2287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0fccc0f3c3c03e0cf8fc133043c10c080f3
noncomputable def c2287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2287tl c2287tr
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2287t⟩
theorem c2287tl_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tl.values = true := by
  decide +kernel
theorem c2287tr_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tr.values = true := by
  decide +kernel
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2287tl c2287tr (by decide +kernel) c2287tl_closed c2287tr_closed
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 2227843397
noncomputable def c2288tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3333f0c03330c03c30f000c3030ccc03f0
noncomputable def c2288tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf8fc1ff043023307cc1f3333cc03043c1
noncomputable def c2288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2288tll c2288tlr
noncomputable def c2288trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0f333cfcf30cccf33fcf8c33f0cff33
noncomputable def c2288trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf0c3cf0fffccc0ff03ff0f
noncomputable def c2288tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2288trl c2288trr
noncomputable def c2288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2288tl c2288tr
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2288t⟩
theorem c2288tll_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288tll.values = true := by
  decide +kernel
theorem c2288tlr_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288tlr.values = true := by
  decide +kernel
theorem c2288tl_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2288tll c2288tlr (by decide +kernel) c2288tll_closed c2288tlr_closed
theorem c2288trl_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288trl.values = true := by
  decide +kernel
theorem c2288trr_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288trr.values = true := by
  decide +kernel
theorem c2288tr_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2288trl c2288trr (by decide +kernel) c2288trl_closed c2288trr_closed
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2288tl c2288tr (by decide +kernel) c2288tl_closed c2288tr_closed
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 2227843557
noncomputable def c2289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fc030703cccf30fc03c30f000c3030ccc33f0
noncomputable def c2289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf0cf80f30f04fc10c083f3
noncomputable def c2289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2289tl c2289tr
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2289t⟩
theorem c2289tl_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tl.values = true := by
  decide +kernel
theorem c2289tr_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tr.values = true := by
  decide +kernel
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2289tl c2289tr (by decide +kernel) c2289tl_closed c2289tr_closed
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 2227843597
noncomputable def c2290tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccfc303cccf00f000c3030ccc30f0
noncomputable def c2290tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc13307cc10f073fc33f3cfc0ff00c1
noncomputable def c2290tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c2290tll c2290tlr
noncomputable def c2290trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff333cfcf30fcff3e0c0833e3cf80f3
noncomputable def c2290trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3ff0f303fc0f3c3cccf
noncomputable def c2290tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2290trl c2290trr
noncomputable def c2290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2290tl c2290tr
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2290t⟩
theorem c2290tll_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tll.values = true := by
  decide +kernel
theorem c2290tlr_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tlr.values = true := by
  decide +kernel
theorem c2290tl_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c2290tll c2290tlr (by decide +kernel) c2290tll_closed c2290tlr_closed
theorem c2290trl_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290trl.values = true := by
  decide +kernel
theorem c2290trr_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290trr.values = true := by
  decide +kernel
theorem c2290tr_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2290trl c2290trr (by decide +kernel) c2290trl_closed c2290trr_closed
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2290tl c2290tr (by decide +kernel) c2290tl_closed c2290tr_closed
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
noncomputable def c2291M : Machine 4 := unpackMachine4 2231043217
noncomputable def c2291tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc133fc000c10c304ccf0000c0c030303c0c3f0
noncomputable def c2291tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f033cc300f0cc3c0f3e0ff04030200cf800f3
noncomputable def c2291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c2291tl c2291tr
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2291t⟩
theorem c2291tl_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291tl.values = true := by
  decide +kernel
theorem c2291tr_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291tr.values = true := by
  decide +kernel
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c2291tl c2291tr (by decide +kernel) c2291tl_closed c2291tr_closed
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
noncomputable def c2292M : Machine 4 := unpackMachine4 2234243257
noncomputable def c2292tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30400c1c0304c00c000c0c030003c30001
noncomputable def c2292tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c080f02c3c0b0302c0f04c00200c08c302
noncomputable def c2292tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c2292tll c2292tlr
noncomputable def c2292tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33c030fc0c3f03f3c03cc03f30c03ff0330c0ccf033c0cfb0cc233308033ec00cc00f3
noncomputable def c2292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c2292tl c2292tr
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0xfcf0ccc00), c2292t⟩
theorem c2292tll_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tll.values = true := by
  decide +kernel
theorem c2292tlr_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tlr.values = true := by
  decide +kernel
theorem c2292tl_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c2292tll c2292tlr (by decide +kernel) c2292tll_closed c2292tlr_closed
theorem c2292tr_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tr.values = true := by
  decide +kernel
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c2292tl c2292tr (by decide +kernel) c2292tl_closed c2292tr_closed
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 2234243457
noncomputable def c2293tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0c1300f330010030400f0000c30030300c300f0
noncomputable def c2293tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f02ccc080f020fc080302cc30403c130f043302
noncomputable def c2293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c2293tll c2293tlr
noncomputable def c2293trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f300cf8c33e003cf3cc2cc3080cc20f308c03e
noncomputable def c2293trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33cc30f0c33f300f30fccc00f0c03c030f
noncomputable def c2293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c2293trl c2293trr
noncomputable def c2293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c2293tl c2293tr
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xcc3300), c2293t⟩
theorem c2293tll_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tll.values = true := by
  decide +kernel
theorem c2293tlr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tlr.values = true := by
  decide +kernel
theorem c2293tl_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c2293tll c2293tlr (by decide +kernel) c2293tll_closed c2293tlr_closed
theorem c2293trl_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trl.values = true := by
  decide +kernel
theorem c2293trr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trr.values = true := by
  decide +kernel
theorem c2293tr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c2293trl c2293trr (by decide +kernel) c2293trl_closed c2293trr_closed
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c2293tl c2293tr (by decide +kernel) c2293tl_closed c2293tr_closed
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 2237443217
noncomputable def c2294tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0400c10c304c3f0000c0c030303c0cff0
noncomputable def c2294tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c300f0cc3c00f300c08033e03cf80cf3
noncomputable def c2294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c2294tl c2294tr
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c2294t⟩
theorem c2294tl_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294tl.values = true := by
  decide +kernel
theorem c2294tr_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294tr.values = true := by
  decide +kernel
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c2294tl c2294tr (by decide +kernel) c2294tl_closed c2294tr_closed
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 3456643217
noncomputable def c2295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c0f3c3ccc33fc0b033f0cf302f008302c304030c0040c13008f02
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2295t⟩
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295t.values = true := by
  decide +kernel
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 4736643217
noncomputable def c2296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ccc0ff0cc03330cc0f33c08302cc0b0c100c00c1c00bf02
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2296t⟩
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296t.values = true := by
  decide +kernel
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 8576643237
noncomputable def c2297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3ccc0f03040300030302
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2297t⟩
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297t.values = true := by
  decide +kernel
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 8576643277
noncomputable def c2298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc33f0cc0f3000830200c000c0304033
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2298t⟩
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298t.values = true := by
  decide +kernel
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 8576643337
noncomputable def c2299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3ccc0f03040300030302
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2299t⟩
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299t.values = true := by
  decide +kernel
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 8576643357
noncomputable def c2300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3303c03330cfc33030400200c000c0004302
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2300t⟩
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300t.values = true := by
  decide +kernel
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 8576643377
noncomputable def c2301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc33f0cc0f3000830200c000c0304033
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2301t⟩
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301t.values = true := by
  decide +kernel
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 8576643397
noncomputable def c2302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30cfc3303cc30200c000c0304033
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2302t⟩
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302t.values = true := by
  decide +kernel
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 8576675437
noncomputable def c2303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0c080f3003c0c100c0c3000f00cd
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2303t⟩
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303t.values = true := by
  decide +kernel
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 8576691437
noncomputable def c2304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3c0cd0c080f33cc003c00c0c300cc00c1
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2304t⟩
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304t.values = true := by
  decide +kernel
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 8576699437
noncomputable def c2305tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f003c30f0f3000c0c30f0c3f30
noncomputable def c2305tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3430d3c34c0d0c040c10037c0d
noncomputable def c2305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c2305tll c2305tlr
noncomputable def c2305trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccc33f0cc3023337ccd0008033
noncomputable def c2305trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3fc0f3c3fcf3fccc0f333ccc0f
noncomputable def c2305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c2305trl c2305trr
noncomputable def c2305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2305tl c2305tr
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2305t⟩
theorem c2305tll_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305tll.values = true := by
  decide +kernel
theorem c2305tlr_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305tlr.values = true := by
  decide +kernel
theorem c2305tl_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c2305tll c2305tlr (by decide +kernel) c2305tll_closed c2305tlr_closed
theorem c2305trl_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305trl.values = true := by
  decide +kernel
theorem c2305trr_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305trr.values = true := by
  decide +kernel
theorem c2305tr_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c2305trl c2305trr (by decide +kernel) c2305trl_closed c2305trr_closed
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2305tl c2305tr (by decide +kernel) c2305tl_closed c2305tr_closed
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 8576707437
noncomputable def c2306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c30203cc0c100c0c3000f00cd
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2306t⟩
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306t.values = true := by
  decide +kernel
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 8576715437
noncomputable def c2307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd00f0c3c0304f3000c0c30f0c3f30
noncomputable def c2307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3ccf30c0833303ccc0f
noncomputable def c2307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2307tl c2307tr
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2307t⟩
theorem c2307tl_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307tl.values = true := by
  decide +kernel
theorem c2307tr_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307tr.values = true := by
  decide +kernel
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2307tl c2307tr (by decide +kernel) c2307tl_closed c2307tr_closed
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 8576771437
noncomputable def c2308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30403c0cf03f000c0c3033c0ff0
noncomputable def c2308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333c0f303f43fd0c083f3
noncomputable def c2308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2308tl c2308tr
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2308t⟩
theorem c2308tl_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308tl.values = true := by
  decide +kernel
theorem c2308tr_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308tr.values = true := by
  decide +kernel
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2308tl c2308tr (by decide +kernel) c2308tl_closed c2308tr_closed
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 8576779437
noncomputable def c2309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cc0f333c0f30ff43020fcc3c10cf00c13fc003030c0cf000f00fd
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2309t⟩
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309t.values = true := by
  decide +kernel
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 8576787437
noncomputable def c2310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0f033c0f30c083c2303c03c030433000c0c303cc00fd
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2310t⟩
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310t.values = true := by
  decide +kernel
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
noncomputable def c2311M : Machine 4 := unpackMachine4 8576795437
noncomputable def c2311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccf03cc3fd0c083f3030403c0cf0cf000c0c303fc00fd
noncomputable def c2311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2311t⟩
theorem c2311t_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311t.values = true := by
  decide +kernel
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
noncomputable def c2312M : Machine 4 := unpackMachine4 8586243457
noncomputable def c2312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc0f00ccc33f0cc0020c08c0100c003c030400e
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2312t⟩
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312t.values = true := by
  decide +kernel
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
noncomputable def c2313M : Machine 4 := unpackMachine4 8595843457
noncomputable def c2313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00e03cc0c100c003c3004302
noncomputable def c2313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2313t⟩
theorem c2313t_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313t.values = true := by
  decide +kernel
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
noncomputable def c2314M : Machine 4 := unpackMachine4 8599043457
noncomputable def c2314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3303cc330038033f0cc0c1000800100c003c3004302
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2314t⟩
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314t.values = true := by
  decide +kernel
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
noncomputable def c2315M : Machine 4 := unpackMachine4 8605443457
noncomputable def c2315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3303c03330cfc33030430200c003c300400e
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2315t⟩
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315t.values = true := by
  decide +kernel
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 8618243457
noncomputable def c2316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302c304c020c08c0100c003cc0f00c1
noncomputable def c2316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff0cc0f3c3cf033fc0803ec0f8c33
noncomputable def c2316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2316tl c2316tr
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2316t⟩
theorem c2316tl_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316tl.values = true := by
  decide +kernel
theorem c2316tr_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316tr.values = true := by
  decide +kernel
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2316tl c2316tr (by decide +kernel) c2316tl_closed c2316tr_closed
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 8627843457
noncomputable def c2317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c13c040c1330433c00c00f000f0c01
noncomputable def c2317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333c0f30c0803e0cf83f3
noncomputable def c2317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2317tl c2317tr
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2317t⟩
theorem c2317tl_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317tl.values = true := by
  decide +kernel
theorem c2317tr_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317tr.values = true := by
  decide +kernel
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2317tl c2317tr (by decide +kernel) c2317tl_closed c2317tr_closed
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 8631043457
noncomputable def c2318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e03cc0c100c003c3004302
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2318t⟩
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318t.values = true := by
  decide +kernel
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 8634243457
noncomputable def c2319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e03cc00f030430200c003c30040c2
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2319t⟩
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319t.values = true := by
  decide +kernel
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 8637443457
noncomputable def c2320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e03cc0c100c003c3004302
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2320t⟩
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 1) c2320t.values = true := by
  decide +kernel
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 8576643477
noncomputable def c2321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c0f3c3ccc33fc0b033f0cf3023008302030403000f303cc304f02
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2321t⟩
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321t.values = true := by
  decide +kernel
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 8576643537
noncomputable def c2322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc0f03cc3f33c3c0c10f0403c00c00f00cf0302
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2322t⟩
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322t.values = true := by
  decide +kernel
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 8576643557
noncomputable def c2323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3ccc0f030403000f0302
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2323t⟩
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323t.values = true := by
  decide +kernel
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 8576643577
noncomputable def c2324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f3003c30200c003c03040c2
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2324t⟩
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324t.values = true := by
  decide +kernel
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 8576643597
noncomputable def c2325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3ccc0f030403000f0302
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2325t⟩
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325t.values = true := by
  decide +kernel
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 9856651217
noncomputable def c2326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3ccc0f00340300304302
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2326t⟩
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326t.values = true := by
  decide +kernel
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 9856667217
noncomputable def c2327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc33f0cc0f3000830200c00c10034033
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2327t⟩
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327t.values = true := by
  decide +kernel
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 9856691217
noncomputable def c2328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3ccc0f00340300304302
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2328t⟩
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328t.values = true := by
  decide +kernel
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
noncomputable def c2329M : Machine 4 := unpackMachine4 9856699217
noncomputable def c2329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3303c03330cfc33003400200c00010304302
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2329t⟩
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329t.values = true := by
  decide +kernel
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 9856707217
noncomputable def c2330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc33f0cc0f3000830200c00c10034033
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2330t⟩
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330t.values = true := by
  decide +kernel
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 9856715217
noncomputable def c2331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30cfc3303cc30200c00c10034033
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2331t⟩
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331t.values = true := by
  decide +kernel
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
noncomputable def c2332M : Machine 4 := unpackMachine4 9856731277
noncomputable def c2332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00b03d03f70fd03070c100c0c30303003d
noncomputable def c2332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff0cc0f3c3cc033cc08f02fc08c33
noncomputable def c2332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2332tl c2332tr
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2332t⟩
theorem c2332tl_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tl.values = true := by
  decide +kernel
theorem c2332tr_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tr.values = true := by
  decide +kernel
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2332tl c2332tr (by decide +kernel) c2332tl_closed c2332tr_closed
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 9856731297
noncomputable def c2333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd00f703d03f40c100c0c3030330c1
noncomputable def c2333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff0cc0f3c3cf033cc08f02fc08c33
noncomputable def c2333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2333tl c2333tr
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2333t⟩
theorem c2333tl_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tl.values = true := by
  decide +kernel
theorem c2333tr_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tr.values = true := by
  decide +kernel
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2333tl c2333tr (by decide +kernel) c2333tl_closed c2333tr_closed
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
noncomputable def c2334M : Machine 4 := unpackMachine4 9856731337
noncomputable def c2334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fd0c080f330300c100c0c30003003d
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2334t⟩
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334t.values = true := by
  decide +kernel
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 9856731397
noncomputable def c2335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f03cc00f30cc30200cfc3303f40c100f4c0c00c0c300004002
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2335t⟩
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335t.values = true := by
  decide +kernel
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 9856731477
noncomputable def c2336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00b03d03f70fd03070c100c0c3030f003d
noncomputable def c2336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff0cc0f3c3cf033cc08f02fc08c33
noncomputable def c2336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2336tl c2336tr
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2336t⟩
theorem c2336tl_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tl.values = true := by
  decide +kernel
theorem c2336tr_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tr.values = true := by
  decide +kernel
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2336tl c2336tr (by decide +kernel) c2336tl_closed c2336tr_closed
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
noncomputable def c2337M : Machine 4 := unpackMachine4 9856731537
noncomputable def c2337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc03040fc33f03fc0fc0ff000c0c3033c0c3c
noncomputable def c2337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3f3303cccf0ff430200f433d03f40f3
noncomputable def c2337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2337tl c2337tr
noncomputable def c2337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2337t⟩
theorem c2337tl_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tl.values = true := by
  decide +kernel
theorem c2337tr_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tr.values = true := by
  decide +kernel
theorem c2337t_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2337tl c2337tr (by decide +kernel) c2337tl_closed c2337tr_closed
noncomputable def c2337 : VerifiedNonhalting4 := ⟨c2337M,
  GhostNGram.check_neverHalts c2337M c2337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2337t_closed)⟩
noncomputable def c2338M : Machine 4 := unpackMachine4 9856731597
noncomputable def c2338tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3cfcf0c3c3fc3ff0f0f3f3033c3c3000c0c303cc3cf0
noncomputable def c2338tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd33f4f3df0f433dfcf40c100f7ffcf3f0ffc0c04c3d
noncomputable def c2338tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2338tll c2338tlr
noncomputable def c2338trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf333ccf33f0cc333fccc30200cfffd0ff4ffd0008c33
noncomputable def c2338trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccf033cccf0f3fc0f3c3fff30fccff3303ff0f
noncomputable def c2338tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2338trl c2338trr
noncomputable def c2338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2338tl c2338tr
noncomputable def c2338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2338t⟩
theorem c2338tll_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tll.values = true := by
  decide +kernel
theorem c2338tlr_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tlr.values = true := by
  decide +kernel
theorem c2338tl_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2338tll c2338tlr (by decide +kernel) c2338tll_closed c2338tlr_closed
theorem c2338trl_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338trl.values = true := by
  decide +kernel
theorem c2338trr_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338trr.values = true := by
  decide +kernel
theorem c2338tr_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2338trl c2338trr (by decide +kernel) c2338trl_closed c2338trr_closed
theorem c2338t_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2338tl c2338tr (by decide +kernel) c2338tl_closed c2338tr_closed
noncomputable def c2338 : VerifiedNonhalting4 := ⟨c2338M,
  GhostNGram.check_neverHalts c2338M c2338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2338t_closed)⟩
noncomputable def c2339M : Machine 4 := unpackMachine4 9875939217
noncomputable def c2339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00e03cc03d00c0c010304302
noncomputable def c2339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2339t⟩
theorem c2339t_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339t.values = true := by
  decide +kernel
noncomputable def c2339 : VerifiedNonhalting4 := ⟨c2339M,
  GhostNGram.check_neverHalts c2339M c2339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2339t_closed)⟩
noncomputable def c2340M : Machine 4 := unpackMachine4 9907939217
noncomputable def c2340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d33043c13f04f0100c00f030040c1
noncomputable def c2340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333c0f30c0803e0cf83f3
noncomputable def c2340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2340tl c2340tr
noncomputable def c2340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2340t⟩
theorem c2340tl_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340tl.values = true := by
  decide +kernel
theorem c2340tr_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340tr.values = true := by
  decide +kernel
theorem c2340t_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2340tl c2340tr (by decide +kernel) c2340tl_closed c2340tr_closed
noncomputable def c2340 : VerifiedNonhalting4 := ⟨c2340M,
  GhostNGram.check_neverHalts c2340M c2340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2340t_closed)⟩
noncomputable def c2341M : Machine 4 := unpackMachine4 9856747217
noncomputable def c2341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c0f3c3ccc33fc0b033f0cf302300830200f403003070c1c0f4f02
noncomputable def c2341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2341t⟩
theorem c2341t_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341t.values = true := by
  decide +kernel
noncomputable def c2341 : VerifiedNonhalting4 := ⟨c2341M,
  GhostNGram.check_neverHalts c2341M c2341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2341t_closed)⟩
noncomputable def c2342M : Machine 4 := unpackMachine4 9856771217
noncomputable def c2342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc0f03cc3f33c3c03d0cf40c100c00f00f04302
noncomputable def c2342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2342t⟩
theorem c2342t_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342t.values = true := by
  decide +kernel
noncomputable def c2342 : VerifiedNonhalting4 := ⟨c2342M,
  GhostNGram.check_neverHalts c2342M c2342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2342t_closed)⟩
noncomputable def c2343M : Machine 4 := unpackMachine4 9856779217
noncomputable def c2343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3ccc0f00f40300304302
noncomputable def c2343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2343t⟩
theorem c2343t_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343t.values = true := by
  decide +kernel
noncomputable def c2343 : VerifiedNonhalting4 := ⟨c2343M,
  GhostNGram.check_neverHalts c2343M c2343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2343t_closed)⟩
noncomputable def c2344M : Machine 4 := unpackMachine4 9856787217
noncomputable def c2344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303fc3300ccc3303cc0020c080c100c000100f40c2
noncomputable def c2344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2344t⟩
theorem c2344t_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344t.values = true := by
  decide +kernel
noncomputable def c2344 : VerifiedNonhalting4 := ⟨c2344M,
  GhostNGram.check_neverHalts c2344M c2344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2344t_closed)⟩
noncomputable def c2345M : Machine 4 := unpackMachine4 9856795217
noncomputable def c2345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3ccc0f00f40300304302
noncomputable def c2345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2345t⟩
theorem c2345t_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345t.values = true := by
  decide +kernel
noncomputable def c2345 : VerifiedNonhalting4 := ⟨c2345M,
  GhostNGram.check_neverHalts c2345M c2345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2345t_closed)⟩
noncomputable def c2346M : Machine 4 := unpackMachine4 11155843217
noncomputable def c2346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3ccc0f0c08030030400e
noncomputable def c2346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2346t⟩
theorem c2346t_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346t.values = true := by
  decide +kernel
noncomputable def c2346 : VerifiedNonhalting4 := ⟨c2346M,
  GhostNGram.check_neverHalts c2346M c2346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2346t_closed)⟩
noncomputable def c2347M : Machine 4 := unpackMachine4 11159043217
noncomputable def c2347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3303c03330cfc33000830200c0001030400e
noncomputable def c2347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2347t⟩
theorem c2347t_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347t.values = true := by
  decide +kernel
noncomputable def c2347 : VerifiedNonhalting4 := ⟨c2347M,
  GhostNGram.check_neverHalts c2347M c2347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2347t_closed)⟩
noncomputable def c2348M : Machine 4 := unpackMachine4 11171867217
noncomputable def c2348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e03cc0cd00c0c300304302
noncomputable def c2348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2348t⟩
theorem c2348t_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348t.values = true := by
  decide +kernel
noncomputable def c2348 : VerifiedNonhalting4 := ⟨c2348M,
  GhostNGram.check_neverHalts c2348M c2348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2348t_closed)⟩
noncomputable def c2349M : Machine 4 := unpackMachine4 11171891217
noncomputable def c2349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3c30200f80f33cc00c100c0c300cc00cd
noncomputable def c2349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2349t⟩
theorem c2349t_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349t.values = true := by
  decide +kernel
noncomputable def c2349 : VerifiedNonhalting4 := ⟨c2349M,
  GhostNGram.check_neverHalts c2349M c2349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2349t_closed)⟩
noncomputable def c2350M : Machine 4 := unpackMachine4 11171947217
noncomputable def c2350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3303cc3e0c0803ef0f80fd33f7c3000c0c300307cfd
noncomputable def c2350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2350t⟩
theorem c2350t_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350t.values = true := by
  decide +kernel
noncomputable def c2350 : VerifiedNonhalting4 := ⟨c2350M,
  GhostNGram.check_neverHalts c2350M c2350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2350t_closed)⟩
noncomputable def c2351M : Machine 4 := unpackMachine4 11171971217
noncomputable def c2351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c10f043f000c0c3033c0ff0
noncomputable def c2351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333c0f30c0803e0cf83f3
noncomputable def c2351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2351tl c2351tr
noncomputable def c2351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2351t⟩
theorem c2351tl_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tl.values = true := by
  decide +kernel
theorem c2351tr_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tr.values = true := by
  decide +kernel
theorem c2351t_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2351tl c2351tr (by decide +kernel) c2351tl_closed c2351tr_closed
noncomputable def c2351 : VerifiedNonhalting4 := ⟨c2351M,
  GhostNGram.check_neverHalts c2351M c2351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2351t_closed)⟩
noncomputable def c2352M : Machine 4 := unpackMachine4 11171987217
noncomputable def c2352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03e03ccc0f03f430200c0c3003043c2
noncomputable def c2352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2352t⟩
theorem c2352t_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352t.values = true := by
  decide +kernel
noncomputable def c2352 : VerifiedNonhalting4 := ⟨c2352M,
  GhostNGram.check_neverHalts c2352M c2352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2352t_closed)⟩
noncomputable def c2353M : Machine 4 := unpackMachine4 11187843217
noncomputable def c2353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc0f03cc3f33c3c30200f80c100c00f00f0433e
noncomputable def c2353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2353t⟩
theorem c2353t_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353t.values = true := by
  decide +kernel
noncomputable def c2353 : VerifiedNonhalting4 := ⟨c2353M,
  GhostNGram.check_neverHalts c2353M c2353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2353t_closed)⟩
noncomputable def c2354M : Machine 4 := unpackMachine4 11191043217
noncomputable def c2354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3ccc0f0c08030030403e
noncomputable def c2354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2354t⟩
theorem c2354t_closed : every (GhostNGram.checkLocal c2354M c2354S 1) c2354t.values = true := by
  decide +kernel
noncomputable def c2354 : VerifiedNonhalting4 := ⟨c2354M,
  GhostNGram.check_neverHalts c2354M c2354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2354t_closed)⟩
noncomputable def c2355M : Machine 4 := unpackMachine4 14976651237
noncomputable def c2355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ccc3fcc08f0203cf0c1333700c00c3c300304302
noncomputable def c2355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2355t⟩
theorem c2355t_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355t.values = true := by
  decide +kernel
noncomputable def c2355 : VerifiedNonhalting4 := ⟨c2355M,
  GhostNGram.check_neverHalts c2355M c2355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2355t_closed)⟩
noncomputable def c2356M : Machine 4 := unpackMachine4 14976651257
noncomputable def c2356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc008ccdf33400200040c100c3c30c0330c1
noncomputable def c2356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff0cc0f3c3cc033cc08f02fc08c33
noncomputable def c2356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2356tl c2356tr
noncomputable def c2356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2356t⟩
theorem c2356tl_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356tl.values = true := by
  decide +kernel
theorem c2356tr_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356tr.values = true := by
  decide +kernel
theorem c2356t_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2356tl c2356tr (by decide +kernel) c2356tl_closed c2356tr_closed
noncomputable def c2356 : VerifiedNonhalting4 := ⟨c2356M,
  GhostNGram.check_neverHalts c2356M c2356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2356t_closed)⟩
noncomputable def c2357M : Machine 4 := unpackMachine4 14976651277
noncomputable def c2357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3023337ccd00080c100c3c30c0330c1
noncomputable def c2357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3ccc333c0bf0200cfc33
noncomputable def c2357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2357tl c2357tr
noncomputable def c2357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2357t⟩
theorem c2357tl_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tl.values = true := by
  decide +kernel
theorem c2357tr_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tr.values = true := by
  decide +kernel
theorem c2357t_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2357tl c2357tr (by decide +kernel) c2357tl_closed c2357tr_closed
noncomputable def c2357 : VerifiedNonhalting4 := ⟨c2357M,
  GhostNGram.check_neverHalts c2357M c2357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2357t_closed)⟩
noncomputable def c2358M : Machine 4 := unpackMachine4 14976651337
noncomputable def c2358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf330fc0cd3334302003300c00c0c30f0c00c1
noncomputable def c2358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2358t⟩
theorem c2358t_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358t.values = true := by
  decide +kernel
noncomputable def c2358 : VerifiedNonhalting4 := ⟨c2358M,
  GhostNGram.check_neverHalts c2358M c2358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2358t_closed)⟩
noncomputable def c2359M : Machine 4 := unpackMachine4 14976651377
noncomputable def c2359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023337ccd30080c100c3c30c0330c1
noncomputable def c2359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff0cc0f3c3cf033cc08f02fc08c33
noncomputable def c2359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2359tl c2359tr
noncomputable def c2359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2359t⟩
theorem c2359tl_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tl.values = true := by
  decide +kernel
theorem c2359tr_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tr.values = true := by
  decide +kernel
theorem c2359t_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2359tl c2359tr (by decide +kernel) c2359tl_closed c2359tr_closed
noncomputable def c2359 : VerifiedNonhalting4 := ⟨c2359M,
  GhostNGram.check_neverHalts c2359M c2359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2359t_closed)⟩
noncomputable def c2360M : Machine 4 := unpackMachine4 14976651477
noncomputable def c2360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3023337ccd30080c100c3c30c0f30c1
noncomputable def c2360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3ccc333c0bf02c0cfc33
noncomputable def c2360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2360tl c2360tr
noncomputable def c2360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2360t⟩
theorem c2360tl_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360tl.values = true := by
  decide +kernel
theorem c2360tr_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360tr.values = true := by
  decide +kernel
theorem c2360t_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2360tl c2360tr (by decide +kernel) c2360tl_closed c2360tr_closed
noncomputable def c2360 : VerifiedNonhalting4 := ⟨c2360M,
  GhostNGram.check_neverHalts c2360M c2360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2360t_closed)⟩
noncomputable def c2361M : Machine 4 := unpackMachine4 14976651537
noncomputable def c2361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc0fc303c00c3c3033c3c3c
noncomputable def c2361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f330fccff0f3430203043c133340f3
noncomputable def c2361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2361tl c2361tr
noncomputable def c2361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2361t⟩
theorem c2361tl_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361tl.values = true := by
  decide +kernel
theorem c2361tr_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361tr.values = true := by
  decide +kernel
theorem c2361t_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2361tl c2361tr (by decide +kernel) c2361tl_closed c2361tr_closed
noncomputable def c2361 : VerifiedNonhalting4 := ⟨c2361M,
  GhostNGram.check_neverHalts c2361M c2361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2361t_closed)⟩
noncomputable def c2362M : Machine 4 := unpackMachine4 14976651577
noncomputable def c2362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370c103370cd00f303c00c0c30f0c00c1
noncomputable def c2362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff0f300ff03fc308cc2cc08f0203080f3
noncomputable def c2362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2362tl c2362tr
noncomputable def c2362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2362t⟩
theorem c2362tl_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362tl.values = true := by
  decide +kernel
theorem c2362tr_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362tr.values = true := by
  decide +kernel
theorem c2362t_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2362tl c2362tr (by decide +kernel) c2362tl_closed c2362tr_closed
noncomputable def c2362 : VerifiedNonhalting4 := ⟨c2362M,
  GhostNGram.check_neverHalts c2362M c2362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2362t_closed)⟩
noncomputable def c2363M : Machine 4 := unpackMachine4 14976659217
noncomputable def c2363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc008ccdf33400203070c100c3c30000700d
noncomputable def c2363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff0cc0f3c3cc033cc08f02fc08c33
noncomputable def c2363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2363tl c2363tr
noncomputable def c2363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2363t⟩
theorem c2363tl_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tl.values = true := by
  decide +kernel
theorem c2363tr_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tr.values = true := by
  decide +kernel
theorem c2363t_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2363tl c2363tr (by decide +kernel) c2363tl_closed c2363tr_closed
noncomputable def c2363 : VerifiedNonhalting4 := ⟨c2363M,
  GhostNGram.check_neverHalts c2363M c2363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2363t_closed)⟩
noncomputable def c2364M : Machine 4 := unpackMachine4 14979867217
noncomputable def c2364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ccc3f3c0b00e03ccccd0c080c100c3c30c307302
noncomputable def c2364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2364t⟩
theorem c2364t_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364t.values = true := by
  decide +kernel
noncomputable def c2364 : VerifiedNonhalting4 := ⟨c2364M,
  GhostNGram.check_neverHalts c2364M c2364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2364t_closed)⟩
noncomputable def c2365M : Machine 4 := unpackMachine4 14983067217
noncomputable def c2365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0bccd000b00203070c100c3c300004ccd
noncomputable def c2365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff0cc0f3c3cc0333c0bf02c038c33
noncomputable def c2365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2365tl c2365tr
noncomputable def c2365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2365t⟩
theorem c2365tl_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365tl.values = true := by
  decide +kernel
theorem c2365tr_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365tr.values = true := by
  decide +kernel
theorem c2365t_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2365tl c2365tr (by decide +kernel) c2365tl_closed c2365tr_closed
noncomputable def c2365 : VerifiedNonhalting4 := ⟨c2365M,
  GhostNGram.check_neverHalts c2365M c2365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2365t_closed)⟩
noncomputable def c2366M : Machine 4 := unpackMachine4 14986267217
noncomputable def c2366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302f3340020c0b0c100c3c300304ccd
noncomputable def c2366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3ccc33fc0b00e00cfc33
noncomputable def c2366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2366tl c2366tr
noncomputable def c2366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2366t⟩
theorem c2366tl_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tl.values = true := by
  decide +kernel
theorem c2366tr_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tr.values = true := by
  decide +kernel
theorem c2366t_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2366tl c2366tr (by decide +kernel) c2366tl_closed c2366tr_closed
noncomputable def c2366 : VerifiedNonhalting4 := ⟨c2366M,
  GhostNGram.check_neverHalts c2366M c2366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2366t_closed)⟩
noncomputable def c2367M : Machine 4 := unpackMachine4 14989467217
noncomputable def c2367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0bccd0c0b0c100c3c300304ccd
noncomputable def c2367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3ccc33fc0b00e00cfc33
noncomputable def c2367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2367tl c2367tr
noncomputable def c2367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2367t⟩
theorem c2367tl_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367tl.values = true := by
  decide +kernel
theorem c2367tr_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367tr.values = true := by
  decide +kernel
theorem c2367t_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2367tl c2367tr (by decide +kernel) c2367tl_closed c2367tr_closed
noncomputable def c2367 : VerifiedNonhalting4 := ⟨c2367M,
  GhostNGram.check_neverHalts c2367M c2367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2367t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part130
