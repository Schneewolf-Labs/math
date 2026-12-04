import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c137M : Machine 4 := unpackMachine4 1720647297
noncomputable def c137tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x83e086e69320f80016534852000594d007821b9a4c83e00059aa214800166a800000000600078000050c01e00021aa21480008534
noncomputable def c137tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe043730400000032810000dccca040004f3328101e199e69320f86679a4c01e166e69320f859b9a4c852166e69321486679a4c
noncomputable def c137tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2287105448524) c137tlll c137tllr
noncomputable def c137tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3c28dccf304f07b733cc17c1edccf306907b733cc17c280b3730690a02cdcc17c1e0b3730690782cdcc13c280b37304003b733cc1
noncomputable def c137tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x653823c293ccf305f0a4f33cc1a4293ccf305f07cf33cc1a428dccf304003cf33cc13c1f3ccf306907cf33cc1
noncomputable def c137tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2133046017217) c137tlrl c137tlrr
noncomputable def c137tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032808357057) c137tll c137tlr
noncomputable def c137trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x83e166e5f4a0f866799be852199e66f807859b97d283e166e66fa14859b99be000086e6678000667999e01e166e66f807866799be
noncomputable def c137trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa4140002d6c003cf33817a4140002c8df050000b5b3c14000100c003800381701e199e5f4a0f866797d2852199e5f48003b733817
noncomputable def c137trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2287164168146) c137trll c137trlr
noncomputable def c137trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7c1edcce19df0a02cd867a4280b3619cf07b7338677c1e0b3619e90782cd8677c28043619e90a010d8673c1e0b3619cf0a02cd867
noncomputable def c137trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x290a4f33867a41f3cce19cf0a4f338677c293cce19cf07cf338673c28dcce19df0a3733867a428dcce19df07cf33867
noncomputable def c137trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2819569694823) c137trrl c137trrr
noncomputable def c137tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1033477609575) c137trl c137trr
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107369346) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x199e6cdca1b9002d3ccdb9982cd021a00200018000), (unpackWindows 11 3 5 0x14851f0a1e14852107c0078520f7c1e783c0038000), c137t⟩
theorem c137tlll_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tlll.values = true := by
  decide +kernel
theorem c137tllr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tllr.values = true := by
  decide +kernel
theorem c137tll_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2287105448524) c137tlll c137tllr (by decide +kernel) c137tlll_closed c137tllr_closed
theorem c137tlrl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tlrl.values = true := by
  decide +kernel
theorem c137tlrr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tlrr.values = true := by
  decide +kernel
theorem c137tlr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2133046017217) c137tlrl c137tlrr (by decide +kernel) c137tlrl_closed c137tlrr_closed
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032808357057) c137tll c137tlr (by decide +kernel) c137tll_closed c137tlr_closed
theorem c137trll_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trll.values = true := by
  decide +kernel
theorem c137trlr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trlr.values = true := by
  decide +kernel
theorem c137trl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2287164168146) c137trll c137trlr (by decide +kernel) c137trll_closed c137trlr_closed
theorem c137trrl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trrl.values = true := by
  decide +kernel
theorem c137trrr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trrr.values = true := by
  decide +kernel
theorem c137trr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2819569694823) c137trrl c137trrr (by decide +kernel) c137trrl_closed c137trrr_closed
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1033477609575) c137trl c137trr (by decide +kernel) c137trl_closed c137trr_closed
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 2) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107369346) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 1723847297
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f233c40f1c3c7cf10f300ccc33000c00c3030c0333cc
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccf033cccf0f3fffe000f3feffc83fe3ff800f
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 1727047297
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf133c3000f10c3c4cf30000c0c03003cc0c00c
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33f0fc30c33f03c300fc803fec000c0fc3
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 1749447297
noncomputable def c140tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30030cff0f3fc0c3f0000c3c03003cc3c3f0
noncomputable def c140tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc4f0f1033c4cf3133c30c03103cc400f1
noncomputable def c140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3852) c140tll c140tlr
noncomputable def c140trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc000c0fce0ff3803f20c3c80cf20f3c833ce
noncomputable def c140trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33cff0f0c33cf00fc0f0c0fc3c3f0c3f0f
noncomputable def c140tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 963) c140trl c140trr
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c140t⟩
theorem c140tll_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tll.values = true := by
  decide +kernel
theorem c140tlr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tlr.values = true := by
  decide +kernel
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3852) c140tll c140tlr (by decide +kernel) c140tll_closed c140tlr_closed
theorem c140trl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140trl.values = true := by
  decide +kernel
theorem c140trr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140trr.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 963) c140trl c140trr (by decide +kernel) c140trl_closed c140trr_closed
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 2) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 1759047297
noncomputable def c141tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x3c15000000564000f096772ca0000140033bbc8000f00033b55c82bb000000ca0000f093b72ca00000000000180000f00000050c01fb000000ca0000f006772ca0
noncomputable def c141tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x6777dd13c15d00019dc10000776e59dc100007cee59dc13c150000086a900007cee4edc10000076e4828100000cee48281000f0000086a9000fd00019dc1
noncomputable def c141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 12929) c141tll c141tlr
noncomputable def c141trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x82a0a00000403000070033b97601e0a0033b97601e0a0000040300000dcb3b91e000070010dec200000dc90538200000ceefb38200000dc9db91e01e0a0010dec2
noncomputable def c141trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x1e0a0001986f000fd000088373c15d00008837000070677786f00007cee488170000006772a1f000009677240300007000038170000776e48817000f00677272b
noncomputable def c141tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2478253059) c141trl c141trr
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 414594) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 4 5 0xdcb3b0033bdc9dbcee5976e590001906777967720677293b72cee4ecee4876e48000080000300000), (unpackWindows 7 4 5 0x3c15d000fd3c150000f001e0a0000700000), c141t⟩
theorem c141tll_closed : every (GhostNGram.checkLocal c141M c141S 3) c141tll.values = true := by
  decide +kernel
theorem c141tlr_closed : every (GhostNGram.checkLocal c141M c141S 3) c141tlr.values = true := by
  decide +kernel
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 3) c141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 12929) c141tll c141tlr (by decide +kernel) c141tll_closed c141tlr_closed
theorem c141trl_closed : every (GhostNGram.checkLocal c141M c141S 3) c141trl.values = true := by
  decide +kernel
theorem c141trr_closed : every (GhostNGram.checkLocal c141M c141S 3) c141trr.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 3) c141tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2478253059) c141trl c141trr (by decide +kernel) c141trl_closed c141trr_closed
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 3) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 414594) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 1781447297
noncomputable def c142t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3cf00f0c33f000300fc833fe0003cf0f1300c400f1003300030f00c0c00c03f3030f2
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3300), c142t⟩
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 2) c142t.values = true := by
  decide +kernel
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 1791047297
noncomputable def c143tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330000c30030c3f0000c0c030f00c0cff0
noncomputable def c143tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc430f13c3c40f3103f300031300c400f1
noncomputable def c143tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c143tll c143tlr
noncomputable def c143trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc000c0ffe0000c03fe0c3c80cf200fc833fe
noncomputable def c143trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c30cf00f3c3f0f0003c300f3c03c00cf
noncomputable def c143tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4035) c143trl c143trr
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0x3c3300), c143t⟩
theorem c143tll_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tll.values = true := by
  decide +kernel
theorem c143tlr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tlr.values = true := by
  decide +kernel
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c143tll c143tlr (by decide +kernel) c143tll_closed c143tlr_closed
theorem c143trl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trl.values = true := by
  decide +kernel
theorem c143trr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trr.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4035) c143trl c143trr (by decide +kernel) c143trl_closed c143trr_closed
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 2) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 1816647297
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f10ffc4033103cc400f133fc0c00c000c0c0f030fc03031
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33f30030cc3c3f0f003380fce033c803f23003b0003
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 2) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 1848647297
noncomputable def c145tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1dd78de511cd75237944749d48de511d27001494400000000600077000050c735c00525100775237944
noncomputable def c145tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3ba40a46ee5ae68291bb9939a0a46ee40038291bb9749d78de510000000328100011bc4a04ee68291bb9
noncomputable def c145tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1981957765444) c145tlll c145tllr
noncomputable def c145tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x749c00522d807700148b6735c00522d80005e3789e00017894e08000523789e01dc0021aaa4e946f1bb93ba51bc6ee5ae946f1bb96b9b1bc6ee64e90291bb9000f1bc6ee4ee6c6f1bb9939b1bc6ee40000065382
noncomputable def c145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1849254550457) c145tll c145tlr
noncomputable def c145trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf1bc5c5cee50000403000e000dc5dcd75e376ca749d48ddb280775e376ca749d78ddb2807752376ca735c0051b29d2700146ca735d78de2d9cd752378b6749d48de2d80775e378b6749d78de2d9cd752376ca
noncomputable def c145trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x93a51bc5d7cee946f175f6ba51bc5d7dae6c6f175f93a40a45d7cee6c6f175f939b1bc5d7cee9029175f6b9a0a45d7e4e6829175f93a4000294dae68000a53939a000294dae90000a533b9a0a45d7dae9029175f
noncomputable def c145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023947049507) c145trl c145trr
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32030030006) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x178de91b80148de20a440018000), (unpackWindows 11 3 5 0x12749ae91dd2749ce6b807749cd6b9a77340038000), c145t⟩
theorem c145tlll_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tlll.values = true := by
  decide +kernel
theorem c145tllr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tllr.values = true := by
  decide +kernel
theorem c145tll_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1981957765444) c145tlll c145tllr (by decide +kernel) c145tlll_closed c145tllr_closed
theorem c145tlr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tlr.values = true := by
  decide +kernel
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1849254550457) c145tll c145tlr (by decide +kernel) c145tll_closed c145tlr_closed
theorem c145trl_closed : every (GhostNGram.checkLocal c145M c145S 2) c145trl.values = true := by
  decide +kernel
theorem c145trr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145trr.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023947049507) c145trl c145trr (by decide +kernel) c145trl_closed c145trr_closed
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 2) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32030030006) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 1858247297
noncomputable def c146t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf3000c30030003c03f2000c0c00c003c70003
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c146t⟩
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 2) c146t.values = true := by
  decide +kernel
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 1986255297
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf00ccccf3fc83f2cfcbff203340f1c3c400c00c0c30c0330cd
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 1986279297
noncomputable def c148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf003cccfffcb3f23fc8033c3370f1033700c00c0c3003c43f2
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c148t⟩
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  decide +kernel
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 1986311297
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc80cdc334332f0300f100c0c30c0330f1
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ccf3f3ccccfffc80330fcb3f23fcb033
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 1986319297
noncomputable def c150tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x1e5100003ae063e5100003ae0ec94c00003554000f200eb555492bb200eb5554000f20000050c531f20000050c7c9490000018000000000001803c949000001805314c000001803c94c00003554
noncomputable def c150tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x3c94c1d6b5dd9ec94c1d6b5dd9000f200075c45531f200075c45000001d6b5dd901e4a00003c2563e4a00003c259299600eb5ae0531ff00075ae00001600eb5ae000000000032819298a00003db1
noncomputable def c150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1095217142496) c150tll c150tlr
noncomputable def c150trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x700003917000001d6b8b1f01e4a0000048363e4a000004839298a0000060fec94c0007b7aa01e4aad6bbeb200000ad6bb3829298f00eb5c7d00000000653823c94c0007b7aa5764aad6bbeb2
noncomputable def c150trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x3c95d1d6b596fec95d1d6b596f5764a000756579298f0000396f000071d6b596f0000700eb8fcb9298f00eb8fcb531f2000788ab3c94c1d6b8b3fec94c1d6b8b3f01e4a00075657
noncomputable def c150tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1039382579371) c150trl c150trr
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 30080195709) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 5 0x1d6b500eb5000750000300000), (unpackWindows 14 4 5 0xec95d3c95d92bb2531f2000f29298fec94c3c94c5764a63e4a01e4a9298a0000700000), c150t⟩
theorem c150tll_closed : every (GhostNGram.checkLocal c150M c150S 3) c150tll.values = true := by
  decide +kernel
theorem c150tlr_closed : every (GhostNGram.checkLocal c150M c150S 3) c150tlr.values = true := by
  decide +kernel
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 3) c150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1095217142496) c150tll c150tlr (by decide +kernel) c150tll_closed c150tlr_closed
theorem c150trl_closed : every (GhostNGram.checkLocal c150M c150S 3) c150trl.values = true := by
  decide +kernel
theorem c150trr_closed : every (GhostNGram.checkLocal c150M c150S 3) c150trr.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 3) c150tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1039382579371) c150trl c150trr (by decide +kernel) c150trl_closed c150trr_closed
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 3) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 30080195709) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 1986335297
noncomputable def c151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f033333fff2cfc8ff200cf0fdc3c40fd303003030c300c03c43f2
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c151t⟩
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  decide +kernel
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 1986383297
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc803f2c0fc800fd30fc7c3f1c03f403f1003c700f13033000300c0c0c00cf033303f1
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf3f33cf3cf3f30cfc003c30cf0cf3ffff2cffc8fff2f3fc80ff2c3fc8cff20ffcb0033
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 2) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 1986391297
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfffcb3f23fc8033c3f70f103f700c00c0c3003c43f2
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 1986399297
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0f103f70fd3333ccc00c0c30c0300f1
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fff3c03cccf0fcf3f33fcbff200ccff3
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 2053447297
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf00ccccf0338ff2ffcb0ce0fc80f1c3c700c00c000c30c73f2
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 2059847297
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc80320fcb3f2f0c40f100c300c30c70f1
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c03330ccccfc338cce003b00e033bcce
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 2063047297
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf003cccfc33bff20338033cfcb0f10fc8c3100c300c03c4ff2
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 2079047297
noncomputable def c158tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccf3300c03330cc0fc33f000c00f0c3c000c
noncomputable def c158tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8ff1ffc43f2f3c43f103c70f133c73f1
noncomputable def c158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c158tll c158tlr
noncomputable def c158trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccc0330ccf333cf38fce033b0ce0f3bfce
noncomputable def c158trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcffc3c0cf0c3f30f3c3cccf
noncomputable def c158tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c158trl c158trr
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c158t⟩
theorem c158tll_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tll.values = true := by
  decide +kernel
theorem c158tlr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tlr.values = true := by
  decide +kernel
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c158tll c158tlr (by decide +kernel) c158tll_closed c158tlr_closed
theorem c158trl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158trl.values = true := by
  decide +kernel
theorem c158trr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158trr.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c158trl c158trr (by decide +kernel) c158trl_closed c158trr_closed
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 2085447297
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f033333f0feffc80fe00cf3f2c3c43f230c4030c030c0c03c4ff2
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 2091847297
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcbc320fcb3f2f0c40f100c300c30c70f1
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c033f0ccccfc3f8cfe30fbc3e03fbcfe
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 2095047297
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8cf1f3c43f230c40f100c3030c0330f1
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c033303cccfcff8ffe03fb0fe0ffbffe
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 2101447297
noncomputable def c162tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x29c50c00000569f000075800057cf2850c4d600015f3ca1629c51f3e3661300001d60000002831431358000000a0c0000000000000c01431a580000003000000007cf8d90c00000759f3e364a0c
noncomputable def c162tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x70057cf8d64758a70f8d98515195629c3e36614545c50c6800000e3594d6289000000140400000000000c5011d629c0057cf5232558a70015f3d48c1d62890000001404000000f8d90c501
noncomputable def c162tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1597183160288168580) c162tll c162tlr
noncomputable def c162trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x758a000000240ca7143000038d36a00758a8d985195c8a9562a36614657200758a0000057c98c4d628000015f260000000000c51c0800000236431470200000015f3e36478a7143057cf8d94e
noncomputable def c162trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x1c50c4c00000d68f9562a53e3661591c01d62857cf8dc672a558a15f3e3719d629c5000057cc3f71431a000000585c00001c00000d6170000073e3643585c758a94f8d985647
noncomputable def c162tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 886473003557193987) c162trl c162trr
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2040346960479904601) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 6 0x15f3e33e366100015f7cf8d90057cf0000053e3643000003000000), (unpackWindows 16 4 6 0x9562a51d62a595629c1d629c71431a58a95650c4d60001d658a71471431329c50c2a558a31358a00758a000007000000), c162t⟩
theorem c162tll_closed : every (GhostNGram.checkLocal c162M c162S 3) c162tll.values = true := by
  decide +kernel
theorem c162tlr_closed : every (GhostNGram.checkLocal c162M c162S 3) c162tlr.values = true := by
  decide +kernel
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 3) c162tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1597183160288168580) c162tll c162tlr (by decide +kernel) c162tll_closed c162tlr_closed
theorem c162trl_closed : every (GhostNGram.checkLocal c162M c162S 3) c162trl.values = true := by
  decide +kernel
theorem c162trr_closed : every (GhostNGram.checkLocal c162M c162S 3) c162trr.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 3) c162tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 886473003557193987) c162trl c162trr (by decide +kernel) c162trl_closed c162trr_closed
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 3) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2040346960479904601) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 2104647297
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc8c3f2f0fc803f230fc7c3f1c0fc803f1003c700f1f0330003030030c0cc0c0c703f1
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf3f33cf3cf3f30cfc003c30cf0cf3f00fefffc800fecffc8cff2f3fc83ff23ffcb0033
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200690) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 2) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200690) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 2107847297
noncomputable def c164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfc3fbff203f8033cfcb0f10fc8c3100c300c03c4ff2
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c164t⟩
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  decide +kernel
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 2114247297
noncomputable def c165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf00ccff2ffcbc330fc8c32f0c80f100c300cc3c73f2
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c165t⟩
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  decide +kernel
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 2178247297
noncomputable def c166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc33ffc8033f0cc3f2cfc80f100c300cc3c4ff2
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c166t⟩
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  decide +kernel
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 2309447297
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff1cfc4ff1c3c73cc03c43f1c33300c03330f000c00f000303cc
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333c00f033fccfff3b3ce3f3bff2cfc8ff20f38033
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 2315847297
noncomputable def c168tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cc03330cc0f3000c00c00f0c3c300c
noncomputable def c168tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc80320fc8ff1c3c43f1cfc7ff1
noncomputable def c168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c168tll c168tlr
noncomputable def c168trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3b3ce3f3b0ceffc800e03383ce
noncomputable def c168trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf30cc00f033fccf
noncomputable def c168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c168trl c168trr
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c168t⟩
theorem c168tll_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tll.values = true := by
  decide +kernel
theorem c168tlr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tlr.values = true := by
  decide +kernel
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c168tll c168tlr (by decide +kernel) c168tll_closed c168tlr_closed
theorem c168trl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168trl.values = true := by
  decide +kernel
theorem c168trr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168trr.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c168trl c168trr (by decide +kernel) c168trl_closed c168trr_closed
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 2319047297
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc8ff1ffc43f103c70f1cfc43cc03330cc003003003c30f0c0333cc
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3c00fff38033cf38ff2ffc83ce3f380cf
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 2325447297
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c4cf0c003c4cff0000c00f30303c0c00c
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33f0ff30c33f00330ffc403f203f3b03f3
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 2) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 2328647297
noncomputable def c171t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cfc00cc3f0f00fc83ff1033c80fce003c4c00c03cc4c3f0000c0c0f033fc033f1
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c171t⟩
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 2) c171t.values = true := by
  decide +kernel
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 2331847297
noncomputable def c172tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ccfc000cc0330f000c033003c03f0
noncomputable def c172tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff333cc3f33ccc03330cc33303cc
noncomputable def c172tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c172tlll c172tllr
noncomputable def c172tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8032c0c8ff1c3c43f1cfc7ff1
noncomputable def c172tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcb3f23fcbf320ccb3323cc83f2
noncomputable def c172tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c172tlrl c172tlrr
noncomputable def c172tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c172tll c172tlr
noncomputable def c172trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf38f0efc3830ec038c0ef03b30e
noncomputable def c172trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc3333cccc333f3bfce00cfc33
noncomputable def c172trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c172trll c172trlr
noncomputable def c172trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c00fc03cff333cfcf30fcfff3
noncomputable def c172trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c172trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13071) c172trrl c172trrr
noncomputable def c172tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c172trl c172trr
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c172t⟩
theorem c172tlll_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tlll.values = true := by
  decide +kernel
theorem c172tllr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tllr.values = true := by
  decide +kernel
theorem c172tll_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c172tlll c172tllr (by decide +kernel) c172tlll_closed c172tllr_closed
theorem c172tlrl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tlrl.values = true := by
  decide +kernel
theorem c172tlrr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tlrr.values = true := by
  decide +kernel
theorem c172tlr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c172tlrl c172tlrr (by decide +kernel) c172tlrl_closed c172tlrr_closed
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c172tll c172tlr (by decide +kernel) c172tll_closed c172tlr_closed
theorem c172trll_closed : every (GhostNGram.checkLocal c172M c172S 1) c172trll.values = true := by
  decide +kernel
theorem c172trlr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172trlr.values = true := by
  decide +kernel
theorem c172trl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c172trll c172trlr (by decide +kernel) c172trll_closed c172trlr_closed
theorem c172trrl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172trrl.values = true := by
  decide +kernel
theorem c172trrr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172trrr.values = true := by
  decide +kernel
theorem c172trr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13071) c172trrl c172trrr (by decide +kernel) c172trrl_closed c172trrr_closed
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c172trl c172trr (by decide +kernel) c172trl_closed c172trr_closed
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 2335047297
noncomputable def c173tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x20a8000953403e1ba75aa20f86e9d6a801e1ba75aa00f800096a883e00025aa20a86e9d6a80001ba764720f8000050c01e1ba254300006e89180000000006020ac000018001e0000143007800096a8
noncomputable def c173tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3e096ed5720f825bb55c04b1d6eef4212c25bbbd082b1d6eef4212c75bbbd082b096eef400f86e9d93c83e1ba764f00786e9d93c83e1ba754d00006e9d93c82a1ba764f012c25bbbd0
noncomputable def c173tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244236399924) c173tlll c173tllr
noncomputable def c173tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1f4eb7704f07d3addc154154eb7704003d3addc13c154eb7705f0553addc1541e04b7704007812ddc13c1e04b7704000512328183e1d6ed5700000003281000e04b7705f07812ddc1
noncomputable def c173tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9194e0800025bba1e7c24dddf784f093777de15424dddf78400000653827c14dddf784f053777de15414dddf7855050003de17c1f4eb7704f050003de17c14000f7840093777de1
noncomputable def c173tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1445210021313) c173tlrl c173tlrr
noncomputable def c173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66695443804) c173tll c173tlr
noncomputable def c173trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x20a825bba3e000096ee8f807825bba3e03e1bbedea80786efb7aa82a1bbedeaa0f86efb7aa03e1d6edea807875bb7aa82a1d6edea80f8007b7aa01e001edeaa0a8007b7aa83e001edeaa0f875bb7aa
noncomputable def c173trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7c14000120c000377448383e1bbedf2a0a86efb7ca03e1bbedf28f0500004830001bbedf280f875bba3e83e1d6ee8f807875bba3e83e096ee8f800075bba3e82a1d6ee8f80786efb7ca
noncomputable def c173trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66611558974) c173trll c173trlr
noncomputable def c173trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x541e000e1bdf07800386f7c1eddd3b0cf07b774ec3541eddd3b0cf07800386f7c14ddd3b0cf053774ec35414ddd3b0cf053774c27000f448e05d5050000c27000eddd3b0c007b774ec3
noncomputable def c173trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5424ddd31ddf093774c770024ddd31dd5053774c777c14ddd31dcf093774c77541eddde1bc007b77786f3c1eddde1bd507d3ad86f7c154eb61bcf07d3ad86f7c1f4eb61bdf07b77786f
noncomputable def c173trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2131647191151) c173trrl c173trrr
noncomputable def c173tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538455) c173trl c173trr
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 123451934) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xdd3bd6ed2ddb7776ee94eb4096ee890013448c0018000), (unpackWindows 17 3 5 0x3e125424784800941f003e105400783e0f541e783c007be0a541478280038000), c173t⟩
theorem c173tlll_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tlll.values = true := by
  decide +kernel
theorem c173tllr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tllr.values = true := by
  decide +kernel
theorem c173tll_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244236399924) c173tlll c173tllr (by decide +kernel) c173tlll_closed c173tllr_closed
theorem c173tlrl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tlrl.values = true := by
  decide +kernel
theorem c173tlrr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tlrr.values = true := by
  decide +kernel
theorem c173tlr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1445210021313) c173tlrl c173tlrr (by decide +kernel) c173tlrl_closed c173tlrr_closed
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66695443804) c173tll c173tlr (by decide +kernel) c173tll_closed c173tlr_closed
theorem c173trll_closed : every (GhostNGram.checkLocal c173M c173S 2) c173trll.values = true := by
  decide +kernel
theorem c173trlr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173trlr.values = true := by
  decide +kernel
theorem c173trl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66611558974) c173trll c173trlr (by decide +kernel) c173trll_closed c173trlr_closed
theorem c173trrl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173trrl.values = true := by
  decide +kernel
theorem c173trrr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173trrr.values = true := by
  decide +kernel
theorem c173trr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2131647191151) c173trrl c173trrr (by decide +kernel) c173trrl_closed c173trrr_closed
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538455) c173trl c173trr (by decide +kernel) c173trl_closed c173trr_closed
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 2) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 123451934) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 2341447297
noncomputable def c174tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc03330cc333000c00c00f0c3c300c
noncomputable def c174tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f1cf30fccff330f1
noncomputable def c174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c174tll c174tlr
noncomputable def c174trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ffbffe00cc3fecfc8ff2ffcb3fe
noncomputable def c174trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c174tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c174trl c174trr
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c174t⟩
theorem c174tll_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tll.values = true := by
  decide +kernel
theorem c174tlr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tlr.values = true := by
  decide +kernel
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c174tll c174tlr (by decide +kernel) c174tll_closed c174tlr_closed
theorem c174trl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174trl.values = true := by
  decide +kernel
theorem c174trr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174trr.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c174trl c174trr (by decide +kernel) c174trl_closed c174trr_closed
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 2347847297
noncomputable def c175tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc03330cc333000c00c00f0c3c300c
noncomputable def c175tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f23fc7ff1f0c83f1cf300f1c3c73f1
noncomputable def c175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c175tll c175tlr
noncomputable def c175trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffe0ffb3fe3ff8cfe3fcbff2f0fbcfe
noncomputable def c175trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cff0cc00fc03cccf
noncomputable def c175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c175trl c175trr
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c175t⟩
theorem c175tll_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tll.values = true := by
  decide +kernel
theorem c175tlr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tlr.values = true := by
  decide +kernel
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c175tll c175tlr (by decide +kernel) c175tll_closed c175tlr_closed
theorem c175trl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175trl.values = true := by
  decide +kernel
theorem c175trr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175trr.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c175trl c175trr (by decide +kernel) c175trl_closed c175trr_closed
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 2351047297
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff1cfc4ff1c3c73cc03c43f1c33300c03330f000c00f000303cc
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333c00f033fccffffb3fe3ffbff2cfc8ff20ff8033
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 2360647297
noncomputable def c177tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e096e69320f800096a8852000254d20f8000050c000000006020ab000018001e0000143007800096a8
noncomputable def c177tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe04b7304000373328100013ccca061486679a4c852096e69300786679a4c83e199e69300000003281
noncomputable def c177tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2265634806348) c177tlll c177tllr
noncomputable def c177tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7c28dccf306907b733cc13c28dccf304f07b733cc17c1e04b7306907812dcc1000edccf305f07b733cc1
noncomputable def c177tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa414000f365f0a4f33cc1a4293ccf306907cf33cc1000f3ccf304f07cf33cc17c1f3ccf304f0a4f33cc1
noncomputable def c177tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2820240784577) c177tlrl c177tlrr
noncomputable def c177tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032806653121) c177tll c177tlr
noncomputable def c177trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e199e66fa0f825b99be852096e66fa14800797aa00019994e0800025b999e000199e667807825b99be
noncomputable def c177trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xedcce05df050000483000e000e05e14866797d2852199e66f807866797d283e199e5f48f050000483
noncomputable def c177trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2265702701502) c177trll c177trlr
noncomputable def c177trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa41edcce19cf07b7338677c1edcce19df0a012d867a4140002c9e90780038673c2804b619e90a012d867
noncomputable def c177trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa4293cce19cf0a4f338677c293cce19df07cf338677c28dcce19e90a37338673c1f3cce19e907cf33867
noncomputable def c177trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1033534388327) c177trrl c177trrr
noncomputable def c177tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1022572567) c177trl c177trr
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xccf296e6799b733025a00240018000), (unpackWindows 12 3 5 0xa428f850f0a429083e003c2907be0f3c1f48280038000), c177t⟩
theorem c177tlll_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tlll.values = true := by
  decide +kernel
theorem c177tllr_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tllr.values = true := by
  decide +kernel
theorem c177tll_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2265634806348) c177tlll c177tllr (by decide +kernel) c177tlll_closed c177tllr_closed
theorem c177tlrl_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tlrl.values = true := by
  decide +kernel
theorem c177tlrr_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tlrr.values = true := by
  decide +kernel
theorem c177tlr_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2820240784577) c177tlrl c177tlrr (by decide +kernel) c177tlrl_closed c177tlrr_closed
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032806653121) c177tll c177tlr (by decide +kernel) c177tll_closed c177tlr_closed
theorem c177trll_closed : every (GhostNGram.checkLocal c177M c177S 2) c177trll.values = true := by
  decide +kernel
theorem c177trlr_closed : every (GhostNGram.checkLocal c177M c177S 2) c177trlr.values = true := by
  decide +kernel
theorem c177trl_closed : every (GhostNGram.checkLocal c177M c177S 2) c177trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2265702701502) c177trll c177trlr (by decide +kernel) c177trll_closed c177trlr_closed
theorem c177trrl_closed : every (GhostNGram.checkLocal c177M c177S 2) c177trrl.values = true := by
  decide +kernel
theorem c177trrr_closed : every (GhostNGram.checkLocal c177M c177S 2) c177trrr.values = true := by
  decide +kernel
theorem c177trr_closed : every (GhostNGram.checkLocal c177M c177S 2) c177trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1033534388327) c177trrl c177trrr (by decide +kernel) c177trrl_closed c177trrr_closed
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1022572567) c177trl c177trr (by decide +kernel) c177trl_closed c177trr_closed
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 2) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 2363847297
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff1cfc4ff1c3c73cc03c43f1c33300c03330f000c00f000303cc
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333c00f033fccffffb3fe3ffbff2cfc8ff20ff8033
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
