import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c1871M : Machine 4 := unpackMachine4 5573447457
noncomputable def c1871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c83f2c3cb0f103c8cf2f0c703130c703c00c003c00c40f1
noncomputable def c1871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0fc00f00ff03cccef3380ce3fcbff2c338003
noncomputable def c1871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1871tl c1871tr
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1871t⟩
theorem c1871tl_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tl.values = true := by
  decide +kernel
theorem c1871tr_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tr.values = true := by
  decide +kernel
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1871tl c1871tr (by decide +kernel) c1871tl_closed c1871tr_closed
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 5576655217
noncomputable def c1872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c83f2c3cb00d03c8cf2c3c7c3103c703100c003130c400d
noncomputable def c1872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0fc00f00ff03cccef3380ce3fcbff2c338003
noncomputable def c1872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1872tl c1872tr
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1872t⟩
theorem c1872tl_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872tl.values = true := by
  decide +kernel
theorem c1872tr_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872tr.values = true := by
  decide +kernel
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1872tl c1872tr (by decide +kernel) c1872tl_closed c1872tr_closed
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 5576695217
noncomputable def c1873tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3313c0c4cc313f0c40330000c030300f0c0c031
noncomputable def c1873tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f20033430f20f3c8cc0d003c40cf130034c30d
noncomputable def c1873tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c1873tll c1873tlr
noncomputable def c1873trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0c3c0c0fc303c030f0c030f33b0003f000fcc03
noncomputable def c1873trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf30c3cf30f0c33ccc0ff330cc00f3c03cfc0f
noncomputable def c1873tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199875) c1873trl c1873trr
noncomputable def c1873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1873tl c1873tr
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c1873t⟩
theorem c1873tll_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873tll.values = true := by
  decide +kernel
theorem c1873tlr_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873tlr.values = true := by
  decide +kernel
theorem c1873tl_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c1873tll c1873tlr (by decide +kernel) c1873tll_closed c1873tlr_closed
theorem c1873trl_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873trl.values = true := by
  decide +kernel
theorem c1873trr_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873trr.values = true := by
  decide +kernel
theorem c1873tr_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199875) c1873trl c1873trr (by decide +kernel) c1873trl_closed c1873trr_closed
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1873tl c1873tr (by decide +kernel) c1873tl_closed c1873tr_closed
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 5576775217
noncomputable def c1874tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x328172a00c36f420a8030dbd0775c0c36f40003830dbd001dc0c36f421d7030dbd072a0dbb6f41dd736edbd0875cdbb6f4000036edbd00000000060000036f318001dcdbb6f420a836edbd0
noncomputable def c1874tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3bba00636e7aee8018db9543b86df6e4eeee1b7db9ebbb86df6e407e8018db9543b76df6e4eeeddb7db9ebbb76df6e40770008da9000176dca0400061b799d000f76df6e4003e1b7db9
noncomputable def c1874tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98972289) c1874tlll c1874tllr
noncomputable def c1874tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x542976ddbb400a61b76ed3ba976ddbb55050018dc1002976ddbb7aea5db76ed3b940063707ae561b7dc1541586df7055055db7dc13b9576df707ae55db7dc13b9586df707ae50018dc1
noncomputable def c1874tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x875cdbefaa9ca836fbeaa01dcdbefaa800036e53820000dbee879dd736fbeaa00000194e0baea00186ed54280061bb407a00186edeba986ddbb550a61b76ed3ba80061bb40004c65382
noncomputable def c1874tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1024989034221) c1874tlrl c1874tlrr
noncomputable def c1874tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1447001427385) c1874tll c1874tlr
noncomputable def c1874trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x21d7031ba7601dc0c6e9d9dd7031ba7682a0dbee9da1d736fba7672a0dbee9d8003831ba7601dcdbee9da0a8031beaa000e046faea1d7031beaa01dc0c6faa9dd7031beaa72a00c6faa9dd736fba76
noncomputable def c1874trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b9586de0dfae561b7837eb9576de0dcfd70000c233b9576de0dd5055db7837000f76ddc5c0038003717000f798dc5c077000050f82a00c6e9d8ee5000040301dcdbcd43c003e1b7717
noncomputable def c1874trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1969245764214) c1874trll c1874trlr
noncomputable def c1874trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x875c0c3557dca8030d55f01dc0c3557dca836ed55f82a0dbb557ddd7030d55f775cdbb557cee561b784f01dcdbb557d50500188373b9400620dfae500188373b9576de13e1d736ed55f
noncomputable def c1874trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xebba0061dbd50e801876f543b86dddbceeee1b776febbb86dddbceee801876febbb76dddbc07e800876f3bbb76dddbdca80000c63775c000318e1d70000c6382a0000318d50eddb776f
noncomputable def c1874trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244123612511) c1874trrl c1874trrr
noncomputable def c1874tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444553652279) c1874trl c1874trr
noncomputable def c1874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244178067114) c1874tl c1874tr
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xc61b7bb6edbcc186b6ed0011798c0018000), (unpackWindows 14 3 5 0x150ef5dd3bba03f60a83950875ceeb80772a0aeb9477280038000), c1874t⟩
theorem c1874tlll_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tlll.values = true := by
  decide +kernel
theorem c1874tllr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tllr.values = true := by
  decide +kernel
theorem c1874tll_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98972289) c1874tlll c1874tllr (by decide +kernel) c1874tlll_closed c1874tllr_closed
theorem c1874tlrl_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tlrl.values = true := by
  decide +kernel
theorem c1874tlrr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tlrr.values = true := by
  decide +kernel
theorem c1874tlr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1024989034221) c1874tlrl c1874tlrr (by decide +kernel) c1874tlrl_closed c1874tlrr_closed
theorem c1874tl_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1447001427385) c1874tll c1874tlr (by decide +kernel) c1874tll_closed c1874tlr_closed
theorem c1874trll_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874trll.values = true := by
  decide +kernel
theorem c1874trlr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874trlr.values = true := by
  decide +kernel
theorem c1874trl_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1969245764214) c1874trll c1874trlr (by decide +kernel) c1874trll_closed c1874trlr_closed
theorem c1874trrl_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874trrl.values = true := by
  decide +kernel
theorem c1874trrr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874trrr.values = true := by
  decide +kernel
theorem c1874trr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244123612511) c1874trrl c1874trrr (by decide +kernel) c1874trrl_closed c1874trrr_closed
theorem c1874tr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444553652279) c1874trl c1874trr (by decide +kernel) c1874trl_closed c1874trr_closed
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244178067114) c1874tl c1874tr (by decide +kernel) c1874tl_closed c1874tr_closed
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 5579895217
noncomputable def c1875tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f10c3c730f1303c400f1c03c7c0f13c0c4c031f00c4c030000c30030f00c3f031
noncomputable def c1875tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f20cfcb33f230fc803f2c0fcbc3f23c3c830f2cc3c8003200037000dc00cbf0f2
noncomputable def c1875tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c1875tll c1875tlr
noncomputable def c1875trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3ce00f3b03ce3c33830cecc33bf0ce3033800cec0338c00e0003b000ef003bc0ce
noncomputable def c1875trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0cfcc33cf0cffc03fc00f3c03c30cf0c00f0003f000cf3ce0cf3b33cefcf38c00f
noncomputable def c1875tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246734) c1875trl c1875trr
noncomputable def c1875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c1875tl c1875tr
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1875t⟩
theorem c1875tll_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875tll.values = true := by
  decide +kernel
theorem c1875tlr_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875tlr.values = true := by
  decide +kernel
theorem c1875tl_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c1875tll c1875tlr (by decide +kernel) c1875tll_closed c1875tlr_closed
theorem c1875trl_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875trl.values = true := by
  decide +kernel
theorem c1875trr_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875trr.values = true := by
  decide +kernel
theorem c1875tr_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246734) c1875trl c1875trr (by decide +kernel) c1875trl_closed c1875trr_closed
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c1875tl c1875tr (by decide +kernel) c1875tl_closed c1875tr_closed
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 5579975217
noncomputable def c1876tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3031cc0c70031300c7c031303c3c0f0000c000f0c03c00031
noncomputable def c1876tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc7c3f10cfc733f100fc703f1fc0c400f1c03c4c3f1
noncomputable def c1876tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c1876tlll c1876tllr
noncomputable def c1876tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f23c3c8c0f2f03c830f2c00c800f2000f7003d000cb00f2
noncomputable def c1876tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc8cff2f3fc83ff2f0fc80ff200fcb03f230fcb0ff2
noncomputable def c1876tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c1876tlrl c1876tlrr
noncomputable def c1876tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c1876tll c1876tlr
noncomputable def c1876trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cecc33b00ce3033bc0ce3003bc00efffc8000ec003800ce
noncomputable def c1876trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3b0fce33f3bcfce30f3bc3cefc33803cec0f380fce
noncomputable def c1876trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c1876trll c1876trlr
noncomputable def c1876trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c3003c003cc00fc000cc0033ff3bffce0000fc003
noncomputable def c1876trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c33cfccf3cf3cff033c30cf3c03ff00f3033f30cf
noncomputable def c1876trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208911) c1876trrl c1876trrr
noncomputable def c1876tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c1876trl c1876trr
noncomputable def c1876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c1876tl c1876tr
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1876t⟩
theorem c1876tlll_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tlll.values = true := by
  decide +kernel
theorem c1876tllr_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tllr.values = true := by
  decide +kernel
theorem c1876tll_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c1876tlll c1876tllr (by decide +kernel) c1876tlll_closed c1876tllr_closed
theorem c1876tlrl_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tlrl.values = true := by
  decide +kernel
theorem c1876tlrr_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tlrr.values = true := by
  decide +kernel
theorem c1876tlr_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c1876tlrl c1876tlrr (by decide +kernel) c1876tlrl_closed c1876tlrr_closed
theorem c1876tl_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c1876tll c1876tlr (by decide +kernel) c1876tll_closed c1876tlr_closed
theorem c1876trll_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876trll.values = true := by
  decide +kernel
theorem c1876trlr_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876trlr.values = true := by
  decide +kernel
theorem c1876trl_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c1876trll c1876trlr (by decide +kernel) c1876trll_closed c1876trlr_closed
theorem c1876trrl_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876trrl.values = true := by
  decide +kernel
theorem c1876trrr_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876trrr.values = true := by
  decide +kernel
theorem c1876trr_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208911) c1876trrl c1876trrr (by decide +kernel) c1876trrl_closed c1876trrr_closed
theorem c1876tr_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c1876trl c1876trr (by decide +kernel) c1876trl_closed c1876trr_closed
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c1876tl c1876tr (by decide +kernel) c1876tl_closed c1876tr_closed
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 5589447257
noncomputable def c1877t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00f0c33fc0030c33b00033003c00f10c3c8c031000c0030c3c0c403f2
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c1877t⟩
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877t.values = true := by
  decide +kernel
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 5589447277
noncomputable def c1878tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3313c0c4c3310ccc4c031000c0033000c303031
noncomputable def c1878tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33803f2003380cf2033c400f20c3c83cf2
noncomputable def c1878tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1878tll c1878tlr
noncomputable def c1878trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccc33030fc0c3c330fc0030f33b00033000f00c3
noncomputable def c1878trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33cf30f0c33cc30f3003c300f3c03c330f
noncomputable def c1878tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249027) c1878trl c1878trr
noncomputable def c1878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c1878tl c1878tr
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c1878t⟩
theorem c1878tll_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tll.values = true := by
  decide +kernel
theorem c1878tlr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tlr.values = true := by
  decide +kernel
theorem c1878tl_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1878tll c1878tlr (by decide +kernel) c1878tll_closed c1878tlr_closed
theorem c1878trl_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878trl.values = true := by
  decide +kernel
theorem c1878trr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878trr.values = true := by
  decide +kernel
theorem c1878tr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249027) c1878trl c1878trr (by decide +kernel) c1878trl_closed c1878trr_closed
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c1878tl c1878tr (by decide +kernel) c1878tl_closed c1878tr_closed
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 5589447297
noncomputable def c1879tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc4033130cc4c031000c0033000c30f031
noncomputable def c1879tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333803f20c3380cf2003c40cf10c3c83cf2
noncomputable def c1879tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c1879tll c1879tlr
noncomputable def c1879trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc330fc0c30330f00c3c000fc0030030cc0c3
noncomputable def c1879trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33cf30f0c33cc30ff330cc00f3c03c330f
noncomputable def c1879tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52419) c1879trl c1879trr
noncomputable def c1879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c1879tl c1879tr
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c1879t⟩
theorem c1879tll_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879tll.values = true := by
  decide +kernel
theorem c1879tlr_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879tlr.values = true := by
  decide +kernel
theorem c1879tl_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c1879tll c1879tlr (by decide +kernel) c1879tll_closed c1879tlr_closed
theorem c1879trl_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879trl.values = true := by
  decide +kernel
theorem c1879trr_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879trr.values = true := by
  decide +kernel
theorem c1879tr_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52419) c1879trl c1879trr (by decide +kernel) c1879trl_closed c1879trr_closed
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c1879tl c1879tr (by decide +kernel) c1879tl_closed c1879tr_closed
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 5589447337
noncomputable def c1880tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f20c338fc31003c430f2300c4f031000c00c3000c30cc31
noncomputable def c1880tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33cf00f3303cfc0fc0c0fc303f000f0c03f300cc00f
noncomputable def c1880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c1880tl c1880tr
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0x3c3300), c1880t⟩
theorem c1880tl_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880tl.values = true := by
  decide +kernel
theorem c1880tr_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880tr.values = true := by
  decide +kernel
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c1880tl c1880tr (by decide +kernel) c1880tl_closed c1880tr_closed
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 5589447357
noncomputable def c1881tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc3130cc40c31330c43c31300c43031000c0033000c30f031
noncomputable def c1881tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc000c00ce0c3383cce0c3c83cf2003c40cf1003c803f2
noncomputable def c1881tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c1881tll c1881tlr
noncomputable def c1881trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc330fc303c030fc0c3f300f0303f000f0c033300cc303
noncomputable def c1881trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33cc30f3cc3c30cf3303c3c0f3003c300f3c03cfc0f
noncomputable def c1881tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249027) c1881trl c1881trr
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c1881t⟩
theorem c1881tll_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tll.values = true := by
  decide +kernel
theorem c1881tlr_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tlr.values = true := by
  decide +kernel
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c1881tll c1881tlr (by decide +kernel) c1881tll_closed c1881tlr_closed
theorem c1881trl_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881trl.values = true := by
  decide +kernel
theorem c1881trr_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881trr.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249027) c1881trl c1881trr (by decide +kernel) c1881trl_closed c1881trr_closed
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 5589447397
noncomputable def c1882tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc3130cc4f031330c43c31000c4c031000c0033000c303031
noncomputable def c1882tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc000c00ce0c3383cce0c3c83cf2003c40cf1003c803f2
noncomputable def c1882tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c1882tll c1882tlr
noncomputable def c1882trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0c3c330cc303f0c0f00c33300fcc03f000c0c03c300f0303
noncomputable def c1882trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33cc30f3cc3c30cf3303c3c0f3003c300f3c03cfc0f
noncomputable def c1882tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249027) c1882trl c1882trr
noncomputable def c1882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c1882tl c1882tr
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c1882t⟩
theorem c1882tll_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tll.values = true := by
  decide +kernel
theorem c1882tlr_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tlr.values = true := by
  decide +kernel
theorem c1882tl_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c1882tll c1882tlr (by decide +kernel) c1882tll_closed c1882tlr_closed
theorem c1882trl_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882trl.values = true := by
  decide +kernel
theorem c1882trr_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882trr.values = true := by
  decide +kernel
theorem c1882tr_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249027) c1882trl c1882trr (by decide +kernel) c1882trl_closed c1882trr_closed
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c1882tl c1882tr (by decide +kernel) c1882tl_closed c1882tr_closed
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 5589447457
noncomputable def c1883tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f20f3c80cf1003c430f10f3c4f03133cc4033c000c00f30300c4ff31
noncomputable def c1883tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf0f33ccf0f3003cf00f3fc3fc003c0f0c03ce0c3383ccec000fc3c3
noncomputable def c1883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1883tl c1883tr
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0x3c3300), c1883t⟩
theorem c1883tl_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tl.values = true := by
  decide +kernel
theorem c1883tr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tr.values = true := by
  decide +kernel
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1883tl c1883tr (by decide +kernel) c1883tl_closed c1883tr_closed
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 5589447477
noncomputable def c1884t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00f0c33fc0030c33b00033003c00f10c3c8c031000c0033c3c0c403f2
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c1884t⟩
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884t.values = true := by
  decide +kernel
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 5589447557
noncomputable def c1885tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc830ce033c430f20f3c8c3313ccc4c031000c0033c3c0c400f1
noncomputable def c1885tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33c3ccf3c03cc30f3cc3f0cc3f330f00c3c000fc003f030cc00f
noncomputable def c1885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c1885tl c1885tr
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c1885t⟩
theorem c1885tl_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tl.values = true := by
  decide +kernel
theorem c1885tr_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tr.values = true := by
  decide +kernel
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c1885tl c1885tr (by decide +kernel) c1885tl_closed c1885tr_closed
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 5589447577
noncomputable def c1886tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333803f20c3380cf2033c430f20f3c8f33130cc43331300c4003000cc0033c3c0c400f1
noncomputable def c1886tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf3cc3c30cf30c3cc00f3c03c330f3330fc0c3c330f00c3c000fc0033030fccc3
noncomputable def c1886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c1886tl c1886tr
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c1886t⟩
theorem c1886tl_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886tl.values = true := by
  decide +kernel
theorem c1886tr_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886tr.values = true := by
  decide +kernel
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c1886tl c1886tr (by decide +kernel) c1886tl_closed c1886tr_closed
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 5589447597
noncomputable def c1887tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc4033130cc4c031000c0033000cf0f031
noncomputable def c1887tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333803f20c3380cf2003c40cf10c3c83cf2
noncomputable def c1887tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c1887tll c1887tlr
noncomputable def c1887tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33cf30f0c33cc30f3003cf00f0cc3cccc30330f0cc33030f0003f000f00c3f030fccc3
noncomputable def c1887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c1887tl c1887tr
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c1887t⟩
theorem c1887tll_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tll.values = true := by
  decide +kernel
theorem c1887tlr_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tlr.values = true := by
  decide +kernel
theorem c1887tl_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c1887tll c1887tlr (by decide +kernel) c1887tll_closed c1887tlr_closed
theorem c1887tr_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tr.values = true := by
  decide +kernel
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c1887tl c1887tr (by decide +kernel) c1887tl_closed c1887tr_closed
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 5592695217
noncomputable def c1888tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f20c33800f100c3430f23c0c4cc31000c00c30300c4fc31
noncomputable def c1888tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33cf00f3303cfc0fc0c0fc303f000f0c03f300cc00f
noncomputable def c1888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c1888tl c1888tr
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0x3c3300), c1888t⟩
theorem c1888tl_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888tl.values = true := by
  decide +kernel
theorem c1888tr_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888tr.values = true := by
  decide +kernel
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c1888tl c1888tr (by decide +kernel) c1888tl_closed c1888tr_closed
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 5592775217
noncomputable def c1889tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1f6005b2c4ecdcb36cb1000f4cd32c4003db32cb1000f2cd32c4003db34cb100016cca2740004b3228100014cc8a0400000032810000000060000066511800001288ca040760008ca9
noncomputable def c1889tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x382d996e01d99b665b80766699daa00019966478000669991e000e04676c8000006538200011194e08ec55334cb93b376cdb2c4ec54b34cb93b156cd32e40006645382
noncomputable def c1889tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1017323416753) c1889tll c1889tlr
noncomputable def c1889trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x766659a4b629d996692cec553327473ed80002c8cec54b327473b156cc9d1c003cb32617000f4cc985c003800361701d8000143c076665150f000f288d85c003db32617
noncomputable def c1889trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xecdd3346673b376cd199c07d800866766d80b66d4d9b666d9b533b372cd199d8a766d9a4b66d99966d4d8a702d9a4b629d9a6692c07602d9a4b01d99b6692d9b66699b53
noncomputable def c1889tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31782967883) c1889trl c1889trr
noncomputable def c1889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1014954460163) c1889tl c1889tr
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x19b6416ce699ccb36cda99b4b36002d6cd299a4b34b6654cca59966510011288c0018000), (unpackWindows 6 3 5 0xecd80fb01d876280038000), c1889t⟩
theorem c1889tll_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tll.values = true := by
  decide +kernel
theorem c1889tlr_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tlr.values = true := by
  decide +kernel
theorem c1889tl_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1017323416753) c1889tll c1889tlr (by decide +kernel) c1889tll_closed c1889tlr_closed
theorem c1889trl_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889trl.values = true := by
  decide +kernel
theorem c1889trr_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889trr.values = true := by
  decide +kernel
theorem c1889tr_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31782967883) c1889trl c1889trr (by decide +kernel) c1889trl_closed c1889trr_closed
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1014954460163) c1889tl c1889tr (by decide +kernel) c1889tl_closed c1889tr_closed
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 5595895217
noncomputable def c1890tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3830ce030c830f200fc8fc31003c4f031000c0c031330c40c0d
noncomputable def c1890tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc0f0c33cc00f3c03ccc0fc0c0fc303f000f0c03f300c3303
noncomputable def c1890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c1890tl c1890tr
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0x3c3300), c1890t⟩
theorem c1890tl_closed : every (GhostNGram.checkLocal c1890M c1890S 2) c1890tl.values = true := by
  decide +kernel
theorem c1890tr_closed : every (GhostNGram.checkLocal c1890M c1890S 2) c1890tr.values = true := by
  decide +kernel
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 2) c1890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c1890tl c1890tr (by decide +kernel) c1890tl_closed c1890tr_closed
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 5599047217
noncomputable def c1891tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf331003c4c3313f0c403310ccc40c31330c43031000c0c0313c0c43c31
noncomputable def c1891tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf000f0c030f33b00033000c00ce0c3383cf20c3c80cf200fc80cce
noncomputable def c1891tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1891tll c1891tlr
noncomputable def c1891trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc330cccc33030fc0c30330fc3030030f0303f300c030330c0f00c3
noncomputable def c1891trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33c3ccf30c3c330f3cc3c3c0f3f03cf00f3003c300f3303c030f
noncomputable def c1891tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249027) c1891trl c1891trr
noncomputable def c1891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52227) c1891tl c1891tr
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c1891t⟩
theorem c1891tll_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891tll.values = true := by
  decide +kernel
theorem c1891tlr_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891tlr.values = true := by
  decide +kernel
theorem c1891tl_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1891tll c1891tlr (by decide +kernel) c1891tll_closed c1891tlr_closed
theorem c1891trl_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891trl.values = true := by
  decide +kernel
theorem c1891trr_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891trr.values = true := by
  decide +kernel
theorem c1891tr_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249027) c1891trl c1891trr (by decide +kernel) c1891trl_closed c1891trr_closed
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52227) c1891tl c1891tr (by decide +kernel) c1891tl_closed c1891tr_closed
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 5605447257
noncomputable def c1892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c83f2c3cb0f103c8cf2f0c703130c7c0c00c0c0c00c40f1
noncomputable def c1892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0fc00f00ff03ccfef3f80fe3fcbff2c3f8003
noncomputable def c1892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1892tl c1892tr
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1892t⟩
theorem c1892tl_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892tl.values = true := by
  decide +kernel
theorem c1892tr_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892tr.values = true := by
  decide +kernel
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1892tl c1892tr (by decide +kernel) c1892tl_closed c1892tr_closed
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 5605447337
noncomputable def c1893t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf3003cf00fc000c03f20c3fbc003003c4c0313c0c4300c000c0000c3c03030f2
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c1893t⟩
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893t.values = true := by
  decide +kernel
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 5605447457
noncomputable def c1894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c83f2c3cb0f103c8cf2f0c703130c7c3c00c0c3c00c40f1
noncomputable def c1894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0fc00f00ff03ccfef3f80fe3fcbff2c3f8003
noncomputable def c1894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1894tl c1894tr
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1894t⟩
theorem c1894tl_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tl.values = true := by
  decide +kernel
theorem c1894tr_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tr.values = true := by
  decide +kernel
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1894tl c1894tr (by decide +kernel) c1894tl_closed c1894tr_closed
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 5605447537
noncomputable def c1895tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x81ace7e63346b39f98c71ec27e63206b09f98cd1ac27e630a5b39f98c55c9f9cde2f827e7368b349f9cda00027e4f1c0000000c0000393c30030a9f9ad60a5b09f98c
noncomputable def c1895tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x1cc0084ca47339ad3290000031405e8f9ce7dc1e9e739f70000f0c5015a3e739f71a8c0c27dc7a30309f707a40427dc007427e69001f39f9a45a30309f71a8f9ce7dc
noncomputable def c1895tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 122326481292) c1895tlll c1895tllr
noncomputable def c1895tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x7ac03097456b39ce5d15ac0309745ab00625d17ac0189745ab00c25d17afe73de056bf9cf7816afe73de05abc0c37811d5e73ddc56bc0c37817af030de056b00625d1
noncomputable def c1895tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x206b096fb2d1ac25bec9c79896fb281a625becb469896fb2296c25bec801d0de956007cf7a55801c84d5327ace739744000314702007ad354c8a59896fb2
noncomputable def c1895tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 114682553809) c1895tlrl c1895tlrr
noncomputable def c1895tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 31474333553) c1895tll c1895tlr
noncomputable def c1895trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x30a000200c730000a0fd1acf78ef8a5b3de3be81acf78ef9c7b3de3bed1ac378ef8a5b0de3be81ac378efb46b396fb2296ce5beca06b396fb271ece5bec9c7b0de3be
noncomputable def c1895trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x6af030825debc0c20977af018825d6bc0620976af018825d6bc0c20971d5e6b713ecd00018431d5008713d570001023007003305c01cf0cc1730a9f958fef80003063
noncomputable def c1895trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 30930094607) c1895trll c1895trlr
noncomputable def c1895trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0xbe0000c30ecd00030c37ace73d27d6b39cf49f6ace73d27d5727e5eaf6ac030d27deb004349f5ac030d27d6b004349f6afe73825debf9ce0976ac010d27deb00c349f
noncomputable def c1895trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x346b39ece771ece7b39ca5b39ece7d1ac27b39dc7b09ece781ace7b39dc7909ece7296c27b39e06909ece7b349f96b3ca5909ece7d1a427b39e06b09ece7
noncomputable def c1895trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 204052781775) c1895trrl c1895trrr
noncomputable def c1895tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 97704009879) c1895trl c1895trr
noncomputable def c1895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 122323300274) c1895tl c1895tr
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 2 6 0x9f9e73030e6bce7c27427018010e4f0083c3003000), (unpackWindows 18 2 6 0xb347af6af5af7ac6ac5acbe071e55cd1a81a2961d51cc30a007000), c1895t⟩
theorem c1895tlll_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tlll.values = true := by
  decide +kernel
theorem c1895tllr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tllr.values = true := by
  decide +kernel
theorem c1895tll_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 122326481292) c1895tlll c1895tllr (by decide +kernel) c1895tlll_closed c1895tllr_closed
theorem c1895tlrl_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tlrl.values = true := by
  decide +kernel
theorem c1895tlrr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tlrr.values = true := by
  decide +kernel
theorem c1895tlr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 114682553809) c1895tlrl c1895tlrr (by decide +kernel) c1895tlrl_closed c1895tlrr_closed
theorem c1895tl_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 31474333553) c1895tll c1895tlr (by decide +kernel) c1895tll_closed c1895tlr_closed
theorem c1895trll_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895trll.values = true := by
  decide +kernel
theorem c1895trlr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895trlr.values = true := by
  decide +kernel
theorem c1895trl_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 30930094607) c1895trll c1895trlr (by decide +kernel) c1895trll_closed c1895trlr_closed
theorem c1895trrl_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895trrl.values = true := by
  decide +kernel
theorem c1895trrr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895trrr.values = true := by
  decide +kernel
theorem c1895trr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 204052781775) c1895trrl c1895trrr (by decide +kernel) c1895trrl_closed c1895trrr_closed
theorem c1895tr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 97704009879) c1895trl c1895trr (by decide +kernel) c1895trl_closed c1895trr_closed
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 122323300274) c1895tl c1895tr (by decide +kernel) c1895tl_closed c1895tr_closed
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 5621447237
noncomputable def c1896t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf3003cf00fc000c03f20c3fbc003003c4c0313c0c400cc000c0000c00f3030f2
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c1896t⟩
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896t.values = true := by
  decide +kernel
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 5621447277
noncomputable def c1897tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1fe0063ae40770008ea972ac0063ae4000766328100018ed5b0000000032810001dab4a055676fb3da857dd8ecf6a00776fb3da801dd8ecf6a000000001800001becc60000063b381c559d8ecf6a15f76fb3da8
noncomputable def c1897tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe0c767face54f7dfdafb953df7f6bee5031dfda3b940c77f6ace5031dfda3b953df7f68003811dfba00015694e080004f7d99e00000194e08003f67beb972add9efae5caff67beb900013194e08008031dace
noncomputable def c1897tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1971255873209) c1897tll c1897tlr
noncomputable def c1897trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb3940c76d3c07763b55373b940c76d3c003f6ad717000e000dc5c003f6637173fdc000308c07763b350f3b94000100c077000050fb3953df67face5031d9fefb940c767f8ee54f7d9fefb953df67f80776fb350f
noncomputable def c1897trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1caff67b77772be0061dddcab767b77701fe0021ddd5676fb356f57ddbecd5bdcab0018777559d8ecd5bd5670000c6357dc000318fee54f7db4f3b953df6d3ece54f7db4f3b940c76d5d5f763b356f
noncomputable def c1897tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4322082544463) c1897trl c1897trr
noncomputable def c1897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023547660798) c1897tl c1897tr
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9efa0c77b3d8018c76bbecf1d9f6ad0011d98c0018000), (unpackWindows 11 3 5 0xe57c07fb95657dcab380777dcab39477280038000), c1897t⟩
theorem c1897tll_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tll.values = true := by
  decide +kernel
theorem c1897tlr_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tlr.values = true := by
  decide +kernel
theorem c1897tl_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1971255873209) c1897tll c1897tlr (by decide +kernel) c1897tll_closed c1897tlr_closed
theorem c1897trl_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897trl.values = true := by
  decide +kernel
theorem c1897trr_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897trr.values = true := by
  decide +kernel
theorem c1897tr_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4322082544463) c1897trl c1897trr (by decide +kernel) c1897trl_closed c1897trr_closed
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023547660798) c1897tl c1897tr (by decide +kernel) c1897tl_closed c1897tr_closed
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 5621447297
noncomputable def c1898tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15d76773ca8575d6dcf2a00776773ca8551d9dcf2a00775b73ca800000000600000677318000016dce0715475b73ca8
noncomputable def c1898tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x72ba005b6e410a0016db901fa005b6e40770008da90000000ca040006e632810001b9b4a05caa0016db9
noncomputable def c1898tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 95893184) c1898tlll c1898tllr
noncomputable def c1898tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xee502dbed200013694e080004f3b99e000e046fae80000065382000fb9e76e5caa6e79db972bbb9e76e40004c65382
noncomputable def c1898tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa3940b6e7d800382db9f63b940b6e7da8e54f3bed2eb940b6fb4800802dbed23b953cefb4bae54f3bed2
noncomputable def c1898tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2810253786834) c1898tlrl c1898tlrr
noncomputable def c1898tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72611884473) c1898tll c1898tlr
noncomputable def c1898trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3800371701dc000143c0775b7350f01dd9dcd43fae54f3b9f600200b6e7d8ee54f3b9f6a3953cee7d8ee50000403
noncomputable def c1898trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x200b6e93e8e502dba4feb940b6e93c0776773537000fb9b5c5cfd70000b2301dd6dcd4dcee502dba4f
noncomputable def c1898trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1055274775) c1898trll c1898trlr
noncomputable def c1898trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x575d6dcd59e1d70000b5b551d6dcd59e1470000b5ba3953cee93fae54f3ba4f551c0002d6d5d70000b5b
noncomputable def c1898trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x72bbb9e5dbc10e801676f72a9b9e5dbc10a001676f575d9dcd59c07e800876f72a80059dbdcae801676f
noncomputable def c1898trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1462276404583) c1898trrl c1898trrr
noncomputable def c1898tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023627475535) c1898trl c1898trr
noncomputable def c1898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4047204366838) c1898tl c1898tr
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x13cec16dee79002d9dcedb9ee6d0011b98c0018000), (unpackWindows 14 3 5 0x10eb95d01fa0851caa0010575caa3807775caa39477280038000), c1898t⟩
theorem c1898tlll_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tlll.values = true := by
  decide +kernel
theorem c1898tllr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tllr.values = true := by
  decide +kernel
theorem c1898tll_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 95893184) c1898tlll c1898tllr (by decide +kernel) c1898tlll_closed c1898tllr_closed
theorem c1898tlrl_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tlrl.values = true := by
  decide +kernel
theorem c1898tlrr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tlrr.values = true := by
  decide +kernel
theorem c1898tlr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2810253786834) c1898tlrl c1898tlrr (by decide +kernel) c1898tlrl_closed c1898tlrr_closed
theorem c1898tl_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72611884473) c1898tll c1898tlr (by decide +kernel) c1898tll_closed c1898tlr_closed
theorem c1898trll_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898trll.values = true := by
  decide +kernel
theorem c1898trlr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898trlr.values = true := by
  decide +kernel
theorem c1898trl_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1055274775) c1898trll c1898trlr (by decide +kernel) c1898trll_closed c1898trlr_closed
theorem c1898trrl_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898trrl.values = true := by
  decide +kernel
theorem c1898trrr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898trrr.values = true := by
  decide +kernel
theorem c1898trr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1462276404583) c1898trrl c1898trrr (by decide +kernel) c1898trrl_closed c1898trrr_closed
theorem c1898tr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023627475535) c1898trl c1898trr (by decide +kernel) c1898trl_closed c1898trr_closed
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4047204366838) c1898tl c1898tr (by decide +kernel) c1898tl_closed c1898tr_closed
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 5621447337
noncomputable def c1899tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c803f2003c40cf10c3c8f03133cc403cc000c00f30300c4ff31
noncomputable def c1899tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33cf00f33c3cff0fc0f0fc3c30f3fb0003f000cc00f
noncomputable def c1899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c1899tl c1899tr
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0x3c3300), c1899t⟩
theorem c1899tl_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tl.values = true := by
  decide +kernel
theorem c1899tr_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tr.values = true := by
  decide +kernel
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c1899tl c1899tr (by decide +kernel) c1899tl_closed c1899tr_closed
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
