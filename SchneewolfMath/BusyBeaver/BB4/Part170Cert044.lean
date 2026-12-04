import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c3196M : Machine 4 := unpackMachine4 3598053217
noncomputable def c3196tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ec80000281bdd8033f700b760019dc0bdd80067700056012bdc00000000060000026af180000a0026ac0b7600cfdc0
noncomputable def c3196tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f7b99fbbb1000a95eeec405b99fbbb12dee67eeec6ec800009990001578ca06ec80006795000004d5e56ec80000ca5
noncomputable def c3196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c3196tll c3196tlr
noncomputable def c3196trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5b812b66e64260000c08002800060e000a9abd838ac800095d52dee0ceeec6f7b833bbb1bb200019f359028000302
noncomputable def c3196trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbdd8000219ef76000683f015804d60fc0560000483bdee033d9b8b7b801966ebdee00659b8b76000982f
noncomputable def c3196tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789066872430) c3196trl c3196trr
noncomputable def c3196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24565234609) c3196tl c3196tr
noncomputable def c3196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x3204d535780cf025600240030000), (unpackWindows 9 3 5 0x5ef72dee02deec85eec2dd802b00028000), c3196t⟩
theorem c3196tll_closed : every (GhostNGram.checkLocal c3196M c3196S 2) c3196tll.values = true := by
  decide +kernel
theorem c3196tlr_closed : every (GhostNGram.checkLocal c3196M c3196S 2) c3196tlr.values = true := by
  decide +kernel
theorem c3196tl_closed : every (GhostNGram.checkLocal c3196M c3196S 2) c3196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c3196tll c3196tlr (by decide +kernel) c3196tll_closed c3196tlr_closed
theorem c3196trl_closed : every (GhostNGram.checkLocal c3196M c3196S 2) c3196trl.values = true := by
  decide +kernel
theorem c3196trr_closed : every (GhostNGram.checkLocal c3196M c3196S 2) c3196trr.values = true := by
  decide +kernel
theorem c3196tr_closed : every (GhostNGram.checkLocal c3196M c3196S 2) c3196tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789066872430) c3196trl c3196trr (by decide +kernel) c3196trl_closed c3196trr_closed
theorem c3196t_closed : every (GhostNGram.checkLocal c3196M c3196S 2) c3196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24565234609) c3196tl c3196tr (by decide +kernel) c3196tl_closed c3196tr_closed
noncomputable def c3196 : VerifiedNonhalting4 := ⟨c3196M,
  GhostNGram.check_neverHalts c3196M c3196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3196t_closed)⟩
noncomputable def c3197M : Machine 4 := unpackMachine4 3598213217
noncomputable def c3197tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x84c7000001404564c0006df4865930001b7d2193120000050164c4800155d02131c000557400000000000c0000002573c3000001400095cc0014c0092df48
noncomputable def c3197tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1964c0155e1491596406df64c5965901b7d9311593005578524000524b7d9310000173c3140400000095cf1564c4800006c94015901b7d931
noncomputable def c3197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c3197tll c3197tlr
noncomputable def c3197trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x2132100054c5e64c480006405a131c0001901664c8400153178000500000c0e32130055785c4c4850000060231c140000180800052573cc0e
noncomputable def c3197trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1964c0000126f15930000948bc014c0095d23f321300000715cc4900000151b15964001b31f996590006cc7e005300000240cc7100000151b
noncomputable def c3197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1481773337726) c3197trl c3197trr
noncomputable def c3197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91336774667101) c3197tl c3197tr
noncomputable def c3197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x1b0095c00152573c024b000240000), (unpackWindows 13 3 6 0x2132164c86131c65964565900565931232131964c15930014c000140000), c3197t⟩
theorem c3197tll_closed : every (GhostNGram.checkLocal c3197M c3197S 2) c3197tll.values = true := by
  decide +kernel
theorem c3197tlr_closed : every (GhostNGram.checkLocal c3197M c3197S 2) c3197tlr.values = true := by
  decide +kernel
theorem c3197tl_closed : every (GhostNGram.checkLocal c3197M c3197S 2) c3197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c3197tll c3197tlr (by decide +kernel) c3197tll_closed c3197tlr_closed
theorem c3197trl_closed : every (GhostNGram.checkLocal c3197M c3197S 2) c3197trl.values = true := by
  decide +kernel
theorem c3197trr_closed : every (GhostNGram.checkLocal c3197M c3197S 2) c3197trr.values = true := by
  decide +kernel
theorem c3197tr_closed : every (GhostNGram.checkLocal c3197M c3197S 2) c3197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1481773337726) c3197trl c3197trr (by decide +kernel) c3197trl_closed c3197trr_closed
theorem c3197t_closed : every (GhostNGram.checkLocal c3197M c3197S 2) c3197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91336774667101) c3197tl c3197tr (by decide +kernel) c3197tl_closed c3197tr_closed
noncomputable def c3197 : VerifiedNonhalting4 := ⟨c3197M,
  GhostNGram.check_neverHalts c3197M c3197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3197t_closed)⟩
noncomputable def c3198M : Machine 4 := unpackMachine4 3598373217
noncomputable def c3198tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca07396001bec8cb240000a04056012bec80000000060000026ef180000a0026ec0b96001bec8
noncomputable def c3198tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2e720df72c4002a57dcb101720df72c59280000a99000004dde561080000a9994200002a672c90000da5
noncomputable def c3198tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98448001) c3198tll c3198tlr
noncomputable def c3198trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2e72006d9d8002a6ef60e017204ad9da50a80003022b2400257759228000302842a0000c08002800060e
noncomputable def c3198trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xce5800025be508000685764a0001a15c056013793f0158000120f2c900068172e5800264be1080006857
noncomputable def c3198tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546703574646) c3198trl c3198trr
noncomputable def c3198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546707123377) c3198tl c3198tr
noncomputable def c3198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xd81374dde04ac0048000), (unpackWindows 12 3 5 0xce725ce405ce59264a12842108672c2e5802b00028000), c3198t⟩
theorem c3198tll_closed : every (GhostNGram.checkLocal c3198M c3198S 2) c3198tll.values = true := by
  decide +kernel
theorem c3198tlr_closed : every (GhostNGram.checkLocal c3198M c3198S 2) c3198tlr.values = true := by
  decide +kernel
theorem c3198tl_closed : every (GhostNGram.checkLocal c3198M c3198S 2) c3198tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98448001) c3198tll c3198tlr (by decide +kernel) c3198tll_closed c3198tlr_closed
theorem c3198trl_closed : every (GhostNGram.checkLocal c3198M c3198S 2) c3198trl.values = true := by
  decide +kernel
theorem c3198trr_closed : every (GhostNGram.checkLocal c3198M c3198S 2) c3198trr.values = true := by
  decide +kernel
theorem c3198tr_closed : every (GhostNGram.checkLocal c3198M c3198S 2) c3198tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546703574646) c3198trl c3198trr (by decide +kernel) c3198trl_closed c3198trr_closed
theorem c3198t_closed : every (GhostNGram.checkLocal c3198M c3198S 2) c3198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546707123377) c3198tl c3198tr (by decide +kernel) c3198tl_closed c3198tr_closed
noncomputable def c3198 : VerifiedNonhalting4 := ⟨c3198M,
  GhostNGram.check_neverHalts c3198M c3198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3198t_closed)⟩
noncomputable def c3199M : Machine 4 := unpackMachine4 3598853217
noncomputable def c3199tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xab200002e94002a579ab10001378ca06ac800002810000000ca040000133795394e0000a04b560017cc0ad58005f30000280099b000000000600000266f180015804af3020538000281
noncomputable def c3199tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15804ce0feb56000085f0158000120cb5a8017666ad6a005d998b56000982f000a99bd8399028000382000a0001838ac800095cd2d6a0be6ac6b5a82f9ab129ca0000e0805a812b666
noncomputable def c3199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24296528561) c3199tl c3199tr
noncomputable def c3199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xb81334cde04ac0048000), (unpackWindows 13 3 5 0x56b52d6a02d6ac856ac2d5802b20539ca7640a53940028000), c3199t⟩
theorem c3199tl_closed : every (GhostNGram.checkLocal c3199M c3199S 2) c3199tl.values = true := by
  decide +kernel
theorem c3199tr_closed : every (GhostNGram.checkLocal c3199M c3199S 2) c3199tr.values = true := by
  decide +kernel
theorem c3199t_closed : every (GhostNGram.checkLocal c3199M c3199S 2) c3199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24296528561) c3199tl c3199tr (by decide +kernel) c3199tl_closed c3199tr_closed
noncomputable def c3199 : VerifiedNonhalting4 := ⟨c3199M,
  GhostNGram.check_neverHalts c3199M c3199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3199t_closed)⟩
noncomputable def c3200M : Machine 4 := unpackMachine4 3599013217
noncomputable def c3200tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16a0be6ac4b5a82f9ab1ab200002e940004de3281000004cde54002a579ab1ab200000a04b560017cc0ad58005f30000280099b000000000600000266f180015804af3000000003281
noncomputable def c3200tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15804ce0feb56000085f0158000120cb5a8017666ad6a005d998b56000982f000a99bd838e738000382000a000183a05380003822b200025735902800038229ce0000e0805a812b666
noncomputable def c3200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979234028209) c3200tl c3200tr
noncomputable def c3200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xb81334cde04ac0048000), (unpackWindows 13 3 5 0x56b52d6a02d6ac856ac2d5802b0e7394e7814ec8140028000), c3200t⟩
theorem c3200tl_closed : every (GhostNGram.checkLocal c3200M c3200S 2) c3200tl.values = true := by
  decide +kernel
theorem c3200tr_closed : every (GhostNGram.checkLocal c3200M c3200S 2) c3200tr.values = true := by
  decide +kernel
theorem c3200t_closed : every (GhostNGram.checkLocal c3200M c3200S 2) c3200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979234028209) c3200tl c3200tr (by decide +kernel) c3200tl_closed c3200tr_closed
noncomputable def c3200 : VerifiedNonhalting4 := ⟨c3200M,
  GhostNGram.check_neverHalts c3200M c3200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3200t_closed)⟩
noncomputable def c3201M : Machine 4 := unpackMachine4 3599653217
noncomputable def c3201tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f760019dc0bb200000a04b760013dc0bdd8004f700b760019dc0015804af700b7600efdc00000000060000026af180000a0026ac2f7600efdc0
noncomputable def c3201tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16e09eeec405b9dfbbb12dee77eeec6f7b9dfbbb1bb200002676ec80000ca50001578ca06ec80007795000004d5e54002a57bbb1
noncomputable def c3201tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c3201tll c3201tlr
noncomputable def c3201trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2dee03bd9b8002800060e000a9abd83805b812b66ebdee0ceeec4ac800095d5bdee09eeec405b833bbb12dee0ceeec59028000382
noncomputable def c3201trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbdd8000219ef76000783f015804d60fef76000084fbdee00659b805600004832dee004d9baf7b801366e2dee00659b8b76000982f
noncomputable def c3201tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262968165998) c3201trl c3201trr
noncomputable def c3201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789068626865) c3201tl c3201tr
noncomputable def c3201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x19026a004d35780ef025600240038000), (unpackWindows 9 3 5 0x5ef72dee02deec85eec2dd802b00028000), c3201t⟩
theorem c3201tll_closed : every (GhostNGram.checkLocal c3201M c3201S 2) c3201tll.values = true := by
  decide +kernel
theorem c3201tlr_closed : every (GhostNGram.checkLocal c3201M c3201S 2) c3201tlr.values = true := by
  decide +kernel
theorem c3201tl_closed : every (GhostNGram.checkLocal c3201M c3201S 2) c3201tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c3201tll c3201tlr (by decide +kernel) c3201tll_closed c3201tlr_closed
theorem c3201trl_closed : every (GhostNGram.checkLocal c3201M c3201S 2) c3201trl.values = true := by
  decide +kernel
theorem c3201trr_closed : every (GhostNGram.checkLocal c3201M c3201S 2) c3201trr.values = true := by
  decide +kernel
theorem c3201tr_closed : every (GhostNGram.checkLocal c3201M c3201S 2) c3201tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262968165998) c3201trl c3201trr (by decide +kernel) c3201trl_closed c3201trr_closed
theorem c3201t_closed : every (GhostNGram.checkLocal c3201M c3201S 2) c3201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789068626865) c3201tl c3201tr (by decide +kernel) c3201tl_closed c3201tr_closed
noncomputable def c3201 : VerifiedNonhalting4 := ⟨c3201M,
  GhostNGram.check_neverHalts c3201M c3201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3201t_closed)⟩
noncomputable def c3202M : Machine 4 := unpackMachine4 3599813217
noncomputable def c3202tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x94280000a07396001bec8cb240000a04056012bec80000000060000026ef180000a0026ec0b96001bec8
noncomputable def c3202tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xce720df72c405c837dcb12e720df72c72c90000da50000000ca040005de3281000004dde54002a57dcb1
noncomputable def c3202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2820182901377) c3202tll c3202tlr
noncomputable def c3202tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xce5800025bcb96000992f015804de4fd9280000a1fce72006d9d805600004838520000287c05c812b6769428001e05a90a0007816000a9bbd8399228000382850a0000e08002800060ecb24001e058b9c801b676
noncomputable def c3202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741150332381) c3202tl c3202tr
noncomputable def c3202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xd81374dde04ac0048000), (unpackWindows 13 3 5 0x67392e7202e690a4a14cb250a41928672c2e5802b00028000), c3202t⟩
theorem c3202tll_closed : every (GhostNGram.checkLocal c3202M c3202S 2) c3202tll.values = true := by
  decide +kernel
theorem c3202tlr_closed : every (GhostNGram.checkLocal c3202M c3202S 2) c3202tlr.values = true := by
  decide +kernel
theorem c3202tl_closed : every (GhostNGram.checkLocal c3202M c3202S 2) c3202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2820182901377) c3202tll c3202tlr (by decide +kernel) c3202tll_closed c3202tlr_closed
theorem c3202tr_closed : every (GhostNGram.checkLocal c3202M c3202S 2) c3202tr.values = true := by
  decide +kernel
theorem c3202t_closed : every (GhostNGram.checkLocal c3202M c3202S 2) c3202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741150332381) c3202tl c3202tr (by decide +kernel) c3202tl_closed c3202tr_closed
noncomputable def c3202 : VerifiedNonhalting4 := ⟨c3202M,
  GhostNGram.check_neverHalts c3202M c3202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3202t_closed)⟩
noncomputable def c3203M : Machine 4 := unpackMachine4 3599973217
noncomputable def c3203tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32c90000281015804afb20b96001bec8ce58006fb232c90015ec00000000060000026ef180000a0026ec3ec90015ec0
noncomputable def c3203tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x339c837dcb1000a95f72c405c837dcb12e720df72c59280000a9d0000000ca040005de3281000004dde572c90000da5
noncomputable def c3203tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4314563084929) c3203tll c3203tlr
noncomputable def c3203trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3ecf8015676000a9bbd83805c812b676cb3e00559d99228000382ce580af7f259f602bdfc92b240025774002800060e
noncomputable def c3203trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xce5800025bc056013793f67d8000255fec90007817ce72006d9d80560000483cb24001e05cb96000992f
noncomputable def c3203tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797924505206) c3203trl c3203trr
noncomputable def c3203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 796182437833) c3203tl c3203tr
noncomputable def c3203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x6c09b80154dde04ac0048000), (unpackWindows 13 3 5 0x7d9fcb3f9ce4b9c80b9fb2596499f6672c2e5802b00028000), c3203t⟩
theorem c3203tll_closed : every (GhostNGram.checkLocal c3203M c3203S 2) c3203tll.values = true := by
  decide +kernel
theorem c3203tlr_closed : every (GhostNGram.checkLocal c3203M c3203S 2) c3203tlr.values = true := by
  decide +kernel
theorem c3203tl_closed : every (GhostNGram.checkLocal c3203M c3203S 2) c3203tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4314563084929) c3203tll c3203tlr (by decide +kernel) c3203tll_closed c3203tlr_closed
theorem c3203trl_closed : every (GhostNGram.checkLocal c3203M c3203S 2) c3203trl.values = true := by
  decide +kernel
theorem c3203trr_closed : every (GhostNGram.checkLocal c3203M c3203S 2) c3203trr.values = true := by
  decide +kernel
theorem c3203tr_closed : every (GhostNGram.checkLocal c3203M c3203S 2) c3203tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797924505206) c3203trl c3203trr (by decide +kernel) c3203trl_closed c3203trr_closed
theorem c3203t_closed : every (GhostNGram.checkLocal c3203M c3203S 2) c3203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 796182437833) c3203tl c3203tr (by decide +kernel) c3203tl_closed c3203tr_closed
noncomputable def c3203 : VerifiedNonhalting4 := ⟨c3203M,
  GhostNGram.check_neverHalts c3203M c3203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3203t_closed)⟩
noncomputable def c3204M : Machine 4 := unpackMachine4 4877093217
noncomputable def c3204tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a9d36e6aa6aa74db9aa90001368ca04000013369572ac000e26556880099a8539499b7360000266d180000000006015630000180000a00266a00000003281
noncomputable def c3204tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15404cdcddd5501337370154000120ed15000048353940002c9caa7000954eaa9c0025539568800050e72ac0000c08002800050e000a99b54394eaa66d566
noncomputable def c3204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970049070789) c3204tl c3204tr
noncomputable def c3204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26699b40048000), (unpackWindows 10 3 5 0x1cab29d555a35538aa73aaa539402a80028000), c3204t⟩
theorem c3204tl_closed : every (GhostNGram.checkLocal c3204M c3204S 2) c3204tl.values = true := by
  decide +kernel
theorem c3204tr_closed : every (GhostNGram.checkLocal c3204M c3204S 2) c3204tr.values = true := by
  decide +kernel
theorem c3204t_closed : every (GhostNGram.checkLocal c3204M c3204S 2) c3204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970049070789) c3204tl c3204tr (by decide +kernel) c3204tl_closed c3204tr_closed
noncomputable def c3204 : VerifiedNonhalting4 := ⟨c3204M,
  GhostNGram.check_neverHalts c3204M c3204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3204t_closed)⟩
noncomputable def c3205M : Machine 4 := unpackMachine4 4877253217
noncomputable def c3205tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4c5a5400000032810001168ca04c53000028100000000600000262d180000a00262a15230000281
noncomputable def c3205tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15404c5cdc05500004835394000249c002a62d50e918a0000c09ca90000302000a0001438aa70009546
noncomputable def c3205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 713635660546) c3205tl c3205tr
noncomputable def c3205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26298b40048000), (unpackWindows 10 3 5 0x1ca9154e539402a952318a6918a53140028000), c3205t⟩
theorem c3205tl_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205tl.values = true := by
  decide +kernel
theorem c3205tr_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205tr.values = true := by
  decide +kernel
theorem c3205t_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 713635660546) c3205tl c3205tr (by decide +kernel) c3205tl_closed c3205tr_closed
noncomputable def c3205 : VerifiedNonhalting4 := ⟨c3205M,
  GhostNGram.check_neverHalts c3205M c3205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3205t_closed)⟩
noncomputable def c3206M : Machine 4 := unpackMachine4 4877413217
noncomputable def c3206t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15404c5cdc05500004835394000249c002a62d50e72a40000c08002800050e2a9c002551a4630000302000004c5a54c6300003020000000ca040000000180000098b460000280098a80001168ca055230000302
noncomputable def c3206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26298b40048000), (unpackWindows 9 3 5 0x39522a9ca7280552a46918c63180028000), c3206t⟩
theorem c3206t_closed : every (GhostNGram.checkLocal c3206M c3206S 2) c3206t.values = true := by
  decide +kernel
noncomputable def c3206 : VerifiedNonhalting4 := ⟨c3206M,
  GhostNGram.check_neverHalts c3206M c3206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3206t_closed)⟩
noncomputable def c3207M : Machine 4 := unpackMachine4 4877573217
noncomputable def c3207tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15750131bd172a80000c080004da3281000004cda554e50131bd1baa8002626000280099a800000000600000266d18072a800262600000003281
noncomputable def c3207tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15404cdcdc05500004835394000289d5750000a27baae0025518aa7000954e000a0001438002a66d50e72ae00255195430000483
noncomputable def c3207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206729958146) c3207tl c3207tr
noncomputable def c3207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26699b40048000), (unpackWindows 10 3 5 0x2eabb957baa8e550aa72aea539402a80028000), c3207t⟩
theorem c3207tl_closed : every (GhostNGram.checkLocal c3207M c3207S 2) c3207tl.values = true := by
  decide +kernel
theorem c3207tr_closed : every (GhostNGram.checkLocal c3207M c3207S 2) c3207tr.values = true := by
  decide +kernel
theorem c3207t_closed : every (GhostNGram.checkLocal c3207M c3207S 2) c3207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206729958146) c3207tl c3207tr (by decide +kernel) c3207tl_closed c3207tr_closed
noncomputable def c3207 : VerifiedNonhalting4 := ⟨c3207M,
  GhostNGram.check_neverHalts c3207M c3207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3207t_closed)⟩
noncomputable def c3208M : Machine 4 := unpackMachine4 4877893217
noncomputable def c3208tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4da3281000004cda56b55466dcb85394001b360000000328153aa00466a0055466dcb800000000600000266d180000a00266a0b55466dcb8
noncomputable def c3208tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa99b543aaa702336d572ac0000c08002800050e2d6b36e6aa6b5acdb9aa9aa9c0366aa4002cdb9aa9016b36e6aa4aa702336d5
noncomputable def c3208tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732024380073) c3208tll c3208tlr
noncomputable def c3208trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2d6b19b5598b5aa66d566ad6a99b559805ac66d566aa9c00455394ea80065662a9c002553aaa7000954e2a9c004553805aa66d566
noncomputable def c3208trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x53940002d1c05502337372d5408cdcdeb550233737015404cdcdcb5501337370154000120dd55000089b53940002c9eb550133737
noncomputable def c3208tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979304756582) c3208trl c3208trr
noncomputable def c3208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744936718) c3208tl c3208tr
noncomputable def c3208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x46604cc008c66d4cda00240030000), (unpackWindows 12 3 5 0xad6a5ad54ea80b5aa9c553ab5516aa539402a80028000), c3208t⟩
theorem c3208tll_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208tll.values = true := by
  decide +kernel
theorem c3208tlr_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208tlr.values = true := by
  decide +kernel
theorem c3208tl_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732024380073) c3208tll c3208tlr (by decide +kernel) c3208tll_closed c3208tlr_closed
theorem c3208trl_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208trl.values = true := by
  decide +kernel
theorem c3208trr_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208trr.values = true := by
  decide +kernel
theorem c3208tr_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979304756582) c3208trl c3208trr (by decide +kernel) c3208trl_closed c3208trr_closed
theorem c3208t_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744936718) c3208tl c3208tr (by decide +kernel) c3208tl_closed c3208tr_closed
noncomputable def c3208 : VerifiedNonhalting4 := ⟨c3208M,
  GhostNGram.check_neverHalts c3208M c3208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3208t_closed)⟩
noncomputable def c3209M : Machine 4 := unpackMachine4 4878053217
noncomputable def c3209tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbaae08366a2ea7020d9a82aae08366a1cab820d9a8000a00266a0aa7020d9a800000000600000266d1800000d9b4601ca7020d9a8
noncomputable def c3209tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x133695baaed9b66a000000032810001368ca04aabb66d9a82a9cd9b66a1ca7366d9a8ba9cd9b66a1cabb66d9a8
noncomputable def c3209tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728160680) c3209tlll c3209tllr
noncomputable def c3209tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14e50006bd1015536ceee54e54db3bb955d536ceee54e541b3bb953940042ee55750010bb9015506ceee557541b3bb9
noncomputable def c3209tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2800050e539536cdb755754db36dd72a80000c0957541b36dd55d40041b7405541b36dd539506cdb740554db36dd
noncomputable def c3209tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1435861321437) c3209tlrl c3209tlrr
noncomputable def c3209tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81475221) c3209tll c3209tlr
noncomputable def c3209trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a9c0835538aa7000954e729c002553aea7000954eba9c0002109cab8000842000ad9b5439cab800081a729c000210aeab8000842
noncomputable def c3209trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1caba66d54e729c99b553aea7266d54e2aae99b553aeab820d54eba9c0835538aab820d54e72ae0835538aa7266d54e
noncomputable def c3209trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1968976221518) c3209trll c3209trlr
noncomputable def c3209trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14e50010737baaed9b553805500004835394000289caabb66d54e2a9cd9b5539ca7366d54eba9cd9b5539cabb66d54e
noncomputable def c3209trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15754db373755d506cdcdc0554db3737539536cdcdc05541b3737015404cdcdd4e5013373755d404cdcdd4e541b3737
noncomputable def c3209trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474516027191) c3209trrl c3209trrr
noncomputable def c3209tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207172904270) c3209trl c3209trr
noncomputable def c3209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 711382286) c3209tl c3209tr
noncomputable def c3209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4db3836604cc008366d4cda08340048000), (unpackWindows 11 3 5 0x1755dcab9557ba9ce538aa72aea539402a80028000), c3209t⟩
theorem c3209tlll_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209tlll.values = true := by
  decide +kernel
theorem c3209tllr_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209tllr.values = true := by
  decide +kernel
theorem c3209tll_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728160680) c3209tlll c3209tllr (by decide +kernel) c3209tlll_closed c3209tllr_closed
theorem c3209tlrl_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209tlrl.values = true := by
  decide +kernel
theorem c3209tlrr_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209tlrr.values = true := by
  decide +kernel
theorem c3209tlr_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1435861321437) c3209tlrl c3209tlrr (by decide +kernel) c3209tlrl_closed c3209tlrr_closed
theorem c3209tl_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81475221) c3209tll c3209tlr (by decide +kernel) c3209tll_closed c3209tlr_closed
theorem c3209trll_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209trll.values = true := by
  decide +kernel
theorem c3209trlr_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209trlr.values = true := by
  decide +kernel
theorem c3209trl_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1968976221518) c3209trll c3209trlr (by decide +kernel) c3209trll_closed c3209trlr_closed
theorem c3209trrl_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209trrl.values = true := by
  decide +kernel
theorem c3209trrr_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209trrr.values = true := by
  decide +kernel
theorem c3209trr_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474516027191) c3209trrl c3209trrr (by decide +kernel) c3209trrl_closed c3209trrr_closed
theorem c3209tr_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207172904270) c3209trl c3209trr (by decide +kernel) c3209trl_closed c3209trr_closed
theorem c3209t_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 711382286) c3209tl c3209tr (by decide +kernel) c3209tl_closed c3209tr_closed
noncomputable def c3209 : VerifiedNonhalting4 := ⟨c3209M,
  GhostNGram.check_neverHalts c3209M c3209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3209t_closed)⟩
noncomputable def c3210M : Machine 4 := unpackMachine4 4878213217
noncomputable def c3210tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1376950000000ca040005da32810001cadca040004b95bb80000000060000026ed180000a0026ea00006395bb8
noncomputable def c3210tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x551b98e42000b29730a8002e25cc2a000bcc730a80006398716000a0001438002a6ed50e00012e61c58aa800dcc2a
noncomputable def c3210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245462590210) c3210tll c3210tlr
noncomputable def c3210trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaad73129720155cc4b9a8aad4a529722ab5894a5c80554a52e6a000b2e55578002e39555e5414001b9a80556252e6a
noncomputable def c3210trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7731cae30155cc7355c0074a5cae3001d8972b8c0554a5cd570154000120d5050000d27015404de0dc055625cd57
noncomputable def c3210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733663037810) c3210trl c3210trr
noncomputable def c3210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732291962206) c3210tl c3210tr
noncomputable def c3210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1cc7312e4a5c01b86e6009be395972bcc4b1294a524dda00240030000), (unpackWindows 5 3 5 0x1550541402a80028000), c3210t⟩
theorem c3210tll_closed : every (GhostNGram.checkLocal c3210M c3210S 2) c3210tll.values = true := by
  decide +kernel
theorem c3210tlr_closed : every (GhostNGram.checkLocal c3210M c3210S 2) c3210tlr.values = true := by
  decide +kernel
theorem c3210tl_closed : every (GhostNGram.checkLocal c3210M c3210S 2) c3210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245462590210) c3210tll c3210tlr (by decide +kernel) c3210tll_closed c3210tlr_closed
theorem c3210trl_closed : every (GhostNGram.checkLocal c3210M c3210S 2) c3210trl.values = true := by
  decide +kernel
theorem c3210trr_closed : every (GhostNGram.checkLocal c3210M c3210S 2) c3210trr.values = true := by
  decide +kernel
theorem c3210tr_closed : every (GhostNGram.checkLocal c3210M c3210S 2) c3210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733663037810) c3210trl c3210trr (by decide +kernel) c3210trl_closed c3210trr_closed
theorem c3210t_closed : every (GhostNGram.checkLocal c3210M c3210S 2) c3210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732291962206) c3210tl c3210tr (by decide +kernel) c3210tl_closed c3210tr_closed
noncomputable def c3210 : VerifiedNonhalting4 := ⟨c3210M,
  GhostNGram.check_neverHalts c3210M c3210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3210t_closed)⟩
noncomputable def c3211M : Machine 4 := unpackMachine4 4878373217
noncomputable def c3211tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbaaed9b66a0002e66d9a8ba9cd9b66a0aabb66d9a872aed9b66a0002b66d9a82a9cd9b66a0000366d18000000000600000266d180000a00266a1ca7366d9a8
noncomputable def c3211tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xba9c08666a0aab82199a8ba9c03666a0aa702199a8729c08666a2eabe66d9a82a9c03666a0aabe66d9a8729d99b66a2ea7666d9a872af99b66a1ca700d99a8
noncomputable def c3211tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732130892200) c3211tlll c3211tllr
noncomputable def c3211tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x55d46cceee40554333bb955d536ceee40551b33bb953946cceee40004db3695015536ceee40004da3281baae08666a00000003281000004cda554e54db3bb9
noncomputable def c3211tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2a66d50e000ad9b543957543336dd72a80000c08002800050e55d536cdb7405543336dd55d50cceee40554db36dd539536cdb754e543336dd
noncomputable def c3211tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1435931720633) c3211tlrl c3211tlrr
noncomputable def c3211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970184231336) c3211tll c3211tlr
noncomputable def c3211trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x72ae99b553aeaba66d54e729c99b553aea7266d54e2aae99b5539ca7000954eba9c002553aeaa0000842baa80002069caa00008422a9c0025538aa7266d54e
noncomputable def c3211trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbaaf99b5538aab80d954eba9d99b5538aabe66d54e72af99b553aeabb66d54e2a9d99b5538aabb66d54e729cd9b553aea7366d54e72aed9b5539ca7666d54e
noncomputable def c3211trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732080559438) c3211trll c3211trlr
noncomputable def c3211trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x539404cdcdd57501337370154000120d4e50000a27015404cdcdcaab821954e72ae0865539ca7021954ebaae0365538aa7021954eba9c086553aeab821954e
noncomputable def c3211trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14e50010a6755d4004299d4e50010cd355d4004334d5750006a6753950ccdcdd5754333737539536cdcdd5754db373701550ccdcdd4e50006cd3
noncomputable def c3211trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22898489143) c3211trrl c3211trrr
noncomputable def c3211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970182919502) c3211trl c3211trr
noncomputable def c3211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778491150) c3211tl c3211tr
noncomputable def c3211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x4320366199cdb302660043336b66d4cda00240030000), (unpackWindows 11 3 5 0x1755dcab9557ba9ce538aa72aea539402a80028000), c3211t⟩
theorem c3211tlll_closed : every (GhostNGram.checkLocal c3211M c3211S 2) c3211tlll.values = true := by
  decide +kernel
theorem c3211tllr_closed : every (GhostNGram.checkLocal c3211M c3211S 2) c3211tllr.values = true := by
  decide +kernel
theorem c3211tll_closed : every (GhostNGram.checkLocal c3211M c3211S 2) c3211tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732130892200) c3211tlll c3211tllr (by decide +kernel) c3211tlll_closed c3211tllr_closed
theorem c3211tlrl_closed : every (GhostNGram.checkLocal c3211M c3211S 2) c3211tlrl.values = true := by
  decide +kernel
theorem c3211tlrr_closed : every (GhostNGram.checkLocal c3211M c3211S 2) c3211tlrr.values = true := by
  decide +kernel
theorem c3211tlr_closed : every (GhostNGram.checkLocal c3211M c3211S 2) c3211tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1435931720633) c3211tlrl c3211tlrr (by decide +kernel) c3211tlrl_closed c3211tlrr_closed
theorem c3211tl_closed : every (GhostNGram.checkLocal c3211M c3211S 2) c3211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970184231336) c3211tll c3211tlr (by decide +kernel) c3211tll_closed c3211tlr_closed
theorem c3211trll_closed : every (GhostNGram.checkLocal c3211M c3211S 2) c3211trll.values = true := by
  decide +kernel
theorem c3211trlr_closed : every (GhostNGram.checkLocal c3211M c3211S 2) c3211trlr.values = true := by
  decide +kernel
theorem c3211trl_closed : every (GhostNGram.checkLocal c3211M c3211S 2) c3211trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732080559438) c3211trll c3211trlr (by decide +kernel) c3211trll_closed c3211trlr_closed
theorem c3211trrl_closed : every (GhostNGram.checkLocal c3211M c3211S 2) c3211trrl.values = true := by
  decide +kernel
theorem c3211trrr_closed : every (GhostNGram.checkLocal c3211M c3211S 2) c3211trrr.values = true := by
  decide +kernel
theorem c3211trr_closed : every (GhostNGram.checkLocal c3211M c3211S 2) c3211trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22898489143) c3211trrl c3211trrr (by decide +kernel) c3211trrl_closed c3211trrr_closed
theorem c3211tr_closed : every (GhostNGram.checkLocal c3211M c3211S 2) c3211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970182919502) c3211trl c3211trr (by decide +kernel) c3211trl_closed c3211trr_closed
theorem c3211t_closed : every (GhostNGram.checkLocal c3211M c3211S 2) c3211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778491150) c3211tl c3211tr (by decide +kernel) c3211tl_closed c3211tr_closed
noncomputable def c3211 : VerifiedNonhalting4 := ⟨c3211M,
  GhostNGram.check_neverHalts c3211M c3211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3211t_closed)⟩
noncomputable def c3212M : Machine 4 := unpackMachine4 4878693217
noncomputable def c3212tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281aa9c00266a14e50071cd856d401c736000280099a8000000006015638000180000099b4600aa700099a8
noncomputable def c3212tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15404cf6e4aad8e39aa9aab638e6aa4aa70e39aa9000004cda55cab000389ddaac000e276aa70e39aa9
noncomputable def c3212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81408641) c3212tll c3212tlr
noncomputable def c3212trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aad800954e000a99b5438aa7000954e2ab60025538002800050edd5404cf6e5cab0000382daac0000e0aaa7000050e
noncomputable def c3212trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdd54000dd1c05501337377554000dd1d4e50000b2756ea01c559805500004835394000120d5b50000b27
noncomputable def c3212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1437338113382) c3212trl c3212trr
noncomputable def c3212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2015683100089) c3212tl c3212tr
noncomputable def c3212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9980714cda00240018000), (unpackWindows 15 3 5 0x1556caaded5672acadd54ead54e2a9cadab7553aaa539402a80028000), c3212t⟩
theorem c3212tll_closed : every (GhostNGram.checkLocal c3212M c3212S 2) c3212tll.values = true := by
  decide +kernel
theorem c3212tlr_closed : every (GhostNGram.checkLocal c3212M c3212S 2) c3212tlr.values = true := by
  decide +kernel
theorem c3212tl_closed : every (GhostNGram.checkLocal c3212M c3212S 2) c3212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81408641) c3212tll c3212tlr (by decide +kernel) c3212tll_closed c3212tlr_closed
theorem c3212trl_closed : every (GhostNGram.checkLocal c3212M c3212S 2) c3212trl.values = true := by
  decide +kernel
theorem c3212trr_closed : every (GhostNGram.checkLocal c3212M c3212S 2) c3212trr.values = true := by
  decide +kernel
theorem c3212tr_closed : every (GhostNGram.checkLocal c3212M c3212S 2) c3212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1437338113382) c3212trl c3212trr (by decide +kernel) c3212trl_closed c3212trr_closed
theorem c3212t_closed : every (GhostNGram.checkLocal c3212M c3212S 2) c3212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2015683100089) c3212tl c3212tr (by decide +kernel) c3212tl_closed c3212tr_closed
noncomputable def c3212 : VerifiedNonhalting4 := ⟨c3212M,
  GhostNGram.check_neverHalts c3212M c3212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3212t_closed)⟩
noncomputable def c3213M : Machine 4 := unpackMachine4 4878853217
noncomputable def c3213tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4c5a5400000032810001168ca04e53800028100000000600000262d180000a00262a15238000281
noncomputable def c3213tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15404c5cdc05500004835394000249c002a62d50e91ca0000e09ca90000382000a0001438aa70009546
noncomputable def c3213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 717930627970) c3213tl c3213tr
noncomputable def c3213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26298b40048000), (unpackWindows 10 3 5 0x1ca9154e539402a95239ca791ca53940028000), c3213t⟩
theorem c3213tl_closed : every (GhostNGram.checkLocal c3213M c3213S 2) c3213tl.values = true := by
  decide +kernel
theorem c3213tr_closed : every (GhostNGram.checkLocal c3213M c3213S 2) c3213tr.values = true := by
  decide +kernel
theorem c3213t_closed : every (GhostNGram.checkLocal c3213M c3213S 2) c3213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 717930627970) c3213tl c3213tr (by decide +kernel) c3213tl_closed c3213tr_closed
noncomputable def c3213 : VerifiedNonhalting4 := ⟨c3213M,
  GhostNGram.check_neverHalts c3213M c3213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3213t_closed)⟩
noncomputable def c3214M : Machine 4 := unpackMachine4 4879013217
noncomputable def c3214t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15404c5cdc05500004835394000249c002a62d50e72a40000e08002800050e2a9c002551a4738000382000004c5a54e7380003820000000ca040000000180000098b460000280098a80001168ca055238000382
noncomputable def c3214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26298b40048000), (unpackWindows 9 3 5 0x39522a9ca7280552a4791ce739c0028000), c3214t⟩
theorem c3214t_closed : every (GhostNGram.checkLocal c3214M c3214S 2) c3214t.values = true := by
  decide +kernel
noncomputable def c3214 : VerifiedNonhalting4 := ⟨c3214M,
  GhostNGram.check_neverHalts c3214M c3214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3214t_closed)⟩
noncomputable def c3215M : Machine 4 := unpackMachine4 4879493217
noncomputable def c3215tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d5a80f9aa9ad6a03e6aa4aa700f9aa90001368ca04000013369553aa03e6aa6b550007cc05394001f36000280099a800000000600000266d1807554001f3000000003281
noncomputable def c3215tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x53940002c9c05501337370154000120dd55000081fad54000207d4ea8007566756a001d598002a66d50e72ac0000e08002800050e2a9c002553ab5a8007566
noncomputable def c3215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2931315180418) c3215tl c3215tr
noncomputable def c3215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1334cda00240038000), (unpackWindows 10 3 5 0x2b5abab553aa553ab553aaa539402a80028000), c3215t⟩
theorem c3215tl_closed : every (GhostNGram.checkLocal c3215M c3215S 2) c3215tl.values = true := by
  decide +kernel
theorem c3215tr_closed : every (GhostNGram.checkLocal c3215M c3215S 2) c3215tr.values = true := by
  decide +kernel
theorem c3215t_closed : every (GhostNGram.checkLocal c3215M c3215S 2) c3215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2931315180418) c3215tl c3215tr (by decide +kernel) c3215tl_closed c3215tr_closed
noncomputable def c3215 : VerifiedNonhalting4 := ⟨c3215M,
  GhostNGram.check_neverHalts c3215M c3215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3215t_closed)⟩
noncomputable def c3216M : Machine 4 := unpackMachine4 4879653217
noncomputable def c3216tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2aaed9b66a1ca7366d9a8ba9cd9b66a0002b66d9a872ae99b66a2eaba66d9a82a9cd9b66a2ea7266d9a82a9c99b66a1ca7266d9a8000a00266a00000000180000099b4600000366d180000a99b66a0aaba66d9a8
noncomputable def c3216tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x157501336dd015404cdb754e501336dd55d536ceee40554db3bb9539536ceee54e50007bd1000004cda5400000032810001368ca05cab80099c0baaed9b66a0aab80099c0baae00267000004db3695
noncomputable def c3216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970239101352) c3216tll c3216tlr
noncomputable def c3216trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1caba66d54eba9c99b5538aaba66d54e2a9c99b5539ca7000954eba9c0025539ca7266d54e72ae0002078002a66d50e000ad9b5439caa0000382539536cdb755754db36dd000a0001438aa7000954e
noncomputable def c3216trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15754db3737015536cdcdd4e54db3737539404cdcdd4e50000a27015404cdcdd57501337370154000120dcabb66d54ebaaed9b553aea7366d54e2a9cd9b5539ca7366d54e2aaed9b55395780000483
noncomputable def c3216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207172904270) c3216trl c3216trr
noncomputable def c3216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22898489053) c3216tl c3216tr
noncomputable def c3216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26d981336cda99b40048000), (unpackWindows 11 3 5 0x1755dcab9557ba9ce538aa72aea539402a80028000), c3216t⟩
theorem c3216tll_closed : every (GhostNGram.checkLocal c3216M c3216S 2) c3216tll.values = true := by
  decide +kernel
theorem c3216tlr_closed : every (GhostNGram.checkLocal c3216M c3216S 2) c3216tlr.values = true := by
  decide +kernel
theorem c3216tl_closed : every (GhostNGram.checkLocal c3216M c3216S 2) c3216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970239101352) c3216tll c3216tlr (by decide +kernel) c3216tll_closed c3216tlr_closed
theorem c3216trl_closed : every (GhostNGram.checkLocal c3216M c3216S 2) c3216trl.values = true := by
  decide +kernel
theorem c3216trr_closed : every (GhostNGram.checkLocal c3216M c3216S 2) c3216trr.values = true := by
  decide +kernel
theorem c3216tr_closed : every (GhostNGram.checkLocal c3216M c3216S 2) c3216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207172904270) c3216trl c3216trr (by decide +kernel) c3216trl_closed c3216trr_closed
theorem c3216t_closed : every (GhostNGram.checkLocal c3216M c3216S 2) c3216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22898489053) c3216tl c3216tr (by decide +kernel) c3216tl_closed c3216tr_closed
noncomputable def c3216 : VerifiedNonhalting4 := ⟨c3216M,
  GhostNGram.check_neverHalts c3216M c3216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3216t_closed)⟩
noncomputable def c3217M : Machine 4 := unpackMachine4 4879813217
noncomputable def c3217tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x64e73820001dc9ce0a92a000038282b40000e080001ce73820000000ca040005da32810000000060000026ed180000a0026ea00000137695
noncomputable def c3217tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xea773dccaa4a9dcf73280551fb9ec203a803f732a92a00fdcca2aa003f72a8002f73dcaa000a0001438002a6ed50e00019ee5c58000773dcba
noncomputable def c3217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 108761986) c3217tll c3217tlr
noncomputable def c3217trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x292a000797603a87ee65da54967b9ed22aa000255795050007eea95247ee7b4800767b9ed29524001fb480071fb9ed275247ee7b49d4967b9ed2
noncomputable def c3217trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d49773da679525dcf699dd4900fda67952403f699c007773da679524000287d5050000d2703a99ee65da92a67b99760154000120c0550137837
noncomputable def c3217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2828806101366) c3217trl c3217trr
noncomputable def c3217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2012460646098) c3217tl c3217tr
noncomputable def c3217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xee7a03f73dc9fb9026e9bb4004f727c9ce739c0038000), (unpackWindows 10 3 5 0x292a01d49524ea48aa8000e541402a80028000), c3217t⟩
theorem c3217tll_closed : every (GhostNGram.checkLocal c3217M c3217S 2) c3217tll.values = true := by
  decide +kernel
theorem c3217tlr_closed : every (GhostNGram.checkLocal c3217M c3217S 2) c3217tlr.values = true := by
  decide +kernel
theorem c3217tl_closed : every (GhostNGram.checkLocal c3217M c3217S 2) c3217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 108761986) c3217tll c3217tlr (by decide +kernel) c3217tll_closed c3217tlr_closed
theorem c3217trl_closed : every (GhostNGram.checkLocal c3217M c3217S 2) c3217trl.values = true := by
  decide +kernel
theorem c3217trr_closed : every (GhostNGram.checkLocal c3217M c3217S 2) c3217trr.values = true := by
  decide +kernel
theorem c3217tr_closed : every (GhostNGram.checkLocal c3217M c3217S 2) c3217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2828806101366) c3217trl c3217trr (by decide +kernel) c3217trl_closed c3217trr_closed
theorem c3217t_closed : every (GhostNGram.checkLocal c3217M c3217S 2) c3217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2012460646098) c3217tl c3217tr (by decide +kernel) c3217tl_closed c3217tr_closed
noncomputable def c3217 : VerifiedNonhalting4 := ⟨c3217M,
  GhostNGram.check_neverHalts c3217M c3217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3217t_closed)⟩
noncomputable def c3218M : Machine 4 := unpackMachine4 4879973217
noncomputable def c3218tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbaaed9b66a0002e66d9a8ba9cd9b66a0aabb66d9a872aed9b66a0002b66d9a82a9cd9b66a0000366d18000000000600000266d180000a00266a1ca7366d9a8
noncomputable def c3218tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cab80f99a8baae03e66a1ca700f99a8ba9c03e66a0aab80f99a872af99b66a2eabe66d9a8729d99b66a2ea7666d9a82aaf99b66a0aa700f99a8
noncomputable def c3218tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732130892200) c3218tlll c3218tllr
noncomputable def c3218tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x55d47cceee54e50133bd155d536ceee40551f33bb953947cceee40004db3695015536ceee40004da3281baa800267000000003281000004cda554e54db3bb9
noncomputable def c3218tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2a66d50e000ad9b5439caa0000382baa80000e08002800050e01547ccdb754e51f336dd015536cdb754e54db36dd55d536cdb755751f336dd
noncomputable def c3218tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474517220305) c3218tlrl c3218tlrr
noncomputable def c3218tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1969779415488) c3218tll c3218tlr
noncomputable def c3218trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2aae99b5539caba66d54e2a9c99b5539ca7266d54eba9c99b553aea7000954e72ae0025538aa7000954e72a8000207aeaa000081e729c002553aeab800954e
noncomputable def c3218trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaabe66d54e72af99b5538aa7666d54e729d99b553aea7666d54e2aaed9b5539cabb66d54e2a9cd9b5539ca7366d54eba9cd9b553aeabb66d54e
noncomputable def c3218trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207172904270) c3218trll c3218trlr
noncomputable def c3218trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15750000a27015404cdcdc05500004835520000120d4e50000a272aae03e5539cab80f954e2a9c03e5539ca700f954eba9c03e553aeab80f954e
noncomputable def c3218trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14e50007a6755d4001e99d5751f337375394001f34d5750007cd355d536cdcdc0551f3373755d404cdcdc0554db3737539536cdcdd4e51f33737
noncomputable def c3218trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1435862513463) c3218trrl c3218trrr
noncomputable def c3218tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207240013134) c3218trl c3218trr
noncomputable def c3218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778491150) c3218tl c3218tr
noncomputable def c3218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x7c9f339b6604cf336b66d4cda00240038000), (unpackWindows 13 3 5 0x5d5772ae555eeaa3954ba9ce538aa72aea539402a80028000), c3218t⟩
theorem c3218tlll_closed : every (GhostNGram.checkLocal c3218M c3218S 2) c3218tlll.values = true := by
  decide +kernel
theorem c3218tllr_closed : every (GhostNGram.checkLocal c3218M c3218S 2) c3218tllr.values = true := by
  decide +kernel
theorem c3218tll_closed : every (GhostNGram.checkLocal c3218M c3218S 2) c3218tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732130892200) c3218tlll c3218tllr (by decide +kernel) c3218tlll_closed c3218tllr_closed
theorem c3218tlrl_closed : every (GhostNGram.checkLocal c3218M c3218S 2) c3218tlrl.values = true := by
  decide +kernel
theorem c3218tlrr_closed : every (GhostNGram.checkLocal c3218M c3218S 2) c3218tlrr.values = true := by
  decide +kernel
theorem c3218tlr_closed : every (GhostNGram.checkLocal c3218M c3218S 2) c3218tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474517220305) c3218tlrl c3218tlrr (by decide +kernel) c3218tlrl_closed c3218tlrr_closed
theorem c3218tl_closed : every (GhostNGram.checkLocal c3218M c3218S 2) c3218tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1969779415488) c3218tll c3218tlr (by decide +kernel) c3218tll_closed c3218tlr_closed
theorem c3218trll_closed : every (GhostNGram.checkLocal c3218M c3218S 2) c3218trll.values = true := by
  decide +kernel
theorem c3218trlr_closed : every (GhostNGram.checkLocal c3218M c3218S 2) c3218trlr.values = true := by
  decide +kernel
theorem c3218trl_closed : every (GhostNGram.checkLocal c3218M c3218S 2) c3218trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207172904270) c3218trll c3218trlr (by decide +kernel) c3218trll_closed c3218trlr_closed
theorem c3218trrl_closed : every (GhostNGram.checkLocal c3218M c3218S 2) c3218trrl.values = true := by
  decide +kernel
theorem c3218trrr_closed : every (GhostNGram.checkLocal c3218M c3218S 2) c3218trrr.values = true := by
  decide +kernel
theorem c3218trr_closed : every (GhostNGram.checkLocal c3218M c3218S 2) c3218trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1435862513463) c3218trrl c3218trrr (by decide +kernel) c3218trrl_closed c3218trrr_closed
theorem c3218tr_closed : every (GhostNGram.checkLocal c3218M c3218S 2) c3218tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207240013134) c3218trl c3218trr (by decide +kernel) c3218trl_closed c3218trr_closed
theorem c3218t_closed : every (GhostNGram.checkLocal c3218M c3218S 2) c3218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778491150) c3218tl c3218tr (by decide +kernel) c3218tl_closed c3218tr_closed
noncomputable def c3218 : VerifiedNonhalting4 := ⟨c3218M,
  GhostNGram.check_neverHalts c3218M c3218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3218t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
