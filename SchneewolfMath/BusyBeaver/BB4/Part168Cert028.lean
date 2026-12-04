import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1783M : Machine 4 := unpackMachine4 136997377
noncomputable def c1783tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbaa4ecc6ec40553aae91d2aa4ecc6ec5526000091d0000000ca0400038e3281649800024759240000281549877663219261dd98c80154001dc5000000001800001571c601924000771400007755c500550000281
noncomputable def c1783tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xaa91dd563bbaa4001d8ee4c9000763b64ae776551800280eeaaa54ae776551a4c90000403000b571d4380003aae382000a000143a4828000382549803ba55657500ee9652a8a0000e0a4c900eeca2
noncomputable def c1783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2527918758833) c1783tl c1783tr
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x7764eeabaae01dd571c0038000), (unpackWindows 12 3 5 0x64aea95e4c95d522aa4c9315264aea0154c9200028000), c1783t⟩
theorem c1783tl_closed : every (GhostNGram.checkLocal c1783M c1783S 2) c1783tl.values = true := by
  decide +kernel
theorem c1783tr_closed : every (GhostNGram.checkLocal c1783M c1783S 2) c1783tr.values = true := by
  decide +kernel
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 2) c1783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2527918758833) c1783tl c1783tr (by decide +kernel) c1783tl_closed c1783tr_closed
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 200997377
noncomputable def c1784tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5400002812a25775f2c22895dd7cb02a24775f2c28ba5dd772c9329775dcb22891dd7cb0a2e8775dcb24ca00077140000775dc500540007714000000006000005dc7180a2e8001dc524ca1dd772c
noncomputable def c1784tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x445003ba5751143aee95d0150ebe63268ba5dd75b99329775d6e51143af98c9a2e8775d6e68ba00075b99328001d6e400038e328193280000a0400000032810150ebba4764ca1dd75b9
noncomputable def c1784tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2798708064897) c1784tll c1784tlr
noncomputable def c1784trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x11263aeebd25d16ebbaf49945baeebd2651603baf4800280eeba25d1603baf4912600eebd265160002878002ddc740e5d1600028780003aee3825d0a0000e099428000382000a00010391260000a1e
noncomputable def c1784trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a25775d8ee2895dd763b2a24775d8ee288ddd74668a24001d8ee2891dd763b8a22775d1991263aeea5e2a22775d199745baeea5e651603ba97912600eea5e6516ebba978a88ddd7466
noncomputable def c1784tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599205206622) c1784trl c1784trr
noncomputable def c1784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722225595266) c1784tl c1784tr
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1775ceebbaee01dd771c0038000), (unpackWindows 13 3 5 0x4994a2e91448a8945112a228931945ae8b445002a00028000), c1784t⟩
theorem c1784tll_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784tll.values = true := by
  decide +kernel
theorem c1784tlr_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784tlr.values = true := by
  decide +kernel
theorem c1784tl_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2798708064897) c1784tll c1784tlr (by decide +kernel) c1784tll_closed c1784tlr_closed
theorem c1784trl_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784trl.values = true := by
  decide +kernel
theorem c1784trr_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784trr.values = true := by
  decide +kernel
theorem c1784tr_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599205206622) c1784trl c1784trr (by decide +kernel) c1784trl_closed c1784trr_closed
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722225595266) c1784tl c1784tr (by decide +kernel) c1784tl_closed c1784tr_closed
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 392997377
noncomputable def c1785tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x82ec776dcb11db00077140000776dc500081ddb72c0150001dc520bb0007714000000006000006dc71800001b76c602cbb0007714
noncomputable def c1785tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb941ddb774015003b27400543b6c9d0000bb76dd92cbb6ddb72c476c776dcb00086ddb72c82edb76dcb11db6ddb72c
noncomputable def c1785tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3073885714220) c1785tlll c1785tllr
noncomputable def c1785tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2e50001fac40543b6ea1d000a764f284002ed93ca10000000ca0400038e328101500000a06cbb0000281476c0000a040003b63281
noncomputable def c1785tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x86ddb5b982ec776d6e6cbb1ddb5b9476c776d6e51db00075b92e51b76fac60bb00075b9b2ec001d6e40081ddb5b9
noncomputable def c1785tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 795674001073) c1785tlrl c1785tlrr
noncomputable def c1785tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 795757885300) c1785tll c1785tlr
noncomputable def c1785trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbb71d03bb6280003820000edb8e08002800040e0150edba9b4a828000382b2edb76d6e51db6ddb5b9015003ba9b57628000382
noncomputable def c1785trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5c80ec44e000a03bb68805cbb6eda20000edbb70bb658000b1e000bb76d0380003b6e8165d960002c7b28e8000b1e
noncomputable def c1785trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 702395406) c1785trll c1785trlr
noncomputable def c1785trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10580eeb6e5d96edbb76bb65bb6eddaca3aedbb76b28e80eedda041603bb76976580eeddaed9603bb768105bb6edda
noncomputable def c1785trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa8a6ddb63bca3aedbadb8a8a000763b2a28776d8ed765bb6eb6eed9603badbb28e80eeb6e0416edbadbbb65bb6eb6e
noncomputable def c1785trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1607795141486) c1785trrl c1785trrr
noncomputable def c1785tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24892589134) c1785trl c1785trr
noncomputable def c1785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2249335879097) c1785tl c1785tr
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6ddb3bb6edb80773b6c01d9b71c0038000), (unpackWindows 13 3 5 0x651d01728edacbb41760021db2d765820b2e5002a00028000), c1785t⟩
theorem c1785tlll_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tlll.values = true := by
  decide +kernel
theorem c1785tllr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tllr.values = true := by
  decide +kernel
theorem c1785tll_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3073885714220) c1785tlll c1785tllr (by decide +kernel) c1785tlll_closed c1785tllr_closed
theorem c1785tlrl_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tlrl.values = true := by
  decide +kernel
theorem c1785tlrr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tlrr.values = true := by
  decide +kernel
theorem c1785tlr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 795674001073) c1785tlrl c1785tlrr (by decide +kernel) c1785tlrl_closed c1785tlrr_closed
theorem c1785tl_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 795757885300) c1785tll c1785tlr (by decide +kernel) c1785tll_closed c1785tlr_closed
theorem c1785trll_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785trll.values = true := by
  decide +kernel
theorem c1785trlr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785trlr.values = true := by
  decide +kernel
theorem c1785trl_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 702395406) c1785trll c1785trlr (by decide +kernel) c1785trll_closed c1785trlr_closed
theorem c1785trrl_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785trrl.values = true := by
  decide +kernel
theorem c1785trrr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785trrr.values = true := by
  decide +kernel
theorem c1785trr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1607795141486) c1785trrl c1785trrr (by decide +kernel) c1785trrl_closed c1785trrr_closed
theorem c1785tr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24892589134) c1785trl c1785trr (by decide +kernel) c1785trl_closed c1785trr_closed
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2249335879097) c1785tl c1785tr (by decide +kernel) c1785tl_closed c1785tr_closed
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 456997377
noncomputable def c1786tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3303230c34cf0d00fc4cf31003c4c00d300c4c3cc33f30c0cc000c00cf003330c331
noncomputable def c1786tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f0f0fc3c030c3ccec000f0cc30c03b33f2cffcb30f20ccc83f32cf3c830ce
noncomputable def c1786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1786tl c1786tr
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1786t⟩
theorem c1786tl_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tl.values = true := by
  decide +kernel
theorem c1786tr_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tr.values = true := by
  decide +kernel
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1786tl c1786tr (by decide +kernel) c1786tl_closed c1786tr_closed
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 712997377
noncomputable def c1787tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xda2de01e1d82c2a2de000ed82cda2de000ed82c2a2de01e1d82cb79780000781400000000001800000087607180000a8000078140000001e1d814
noncomputable def c1787tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x2a2cf000f0a74017688761d9d82ef688761d9d8def688761d9d8def683b61d9d8000a83b61d9d8017683b61d9d82ef683b61d9d8000a88761d9d8
noncomputable def c1787tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3838184639199796) c1787tlll c1787tllr
noncomputable def c1787tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x2ef7b6c3b3da1000056c3b3da1000bb6c3b3da10177b6c3b3da100000ec0e3281000a800000281b7978000002810000000003281000a83c3b0b1d
noncomputable def c1787tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xda2de000f05d1da2de000075d12a2de000f05d12ef7bec3b3da100005ec3b3da1000bbec3b3da10177bec3b3da1def7bec3b3da1
noncomputable def c1787tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3922488073076129) c1787tlrl c1787tlrr
noncomputable def c1787tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3838184640154228) c1787tll c1787tlr
noncomputable def c1787trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x50000040e0150500000382f2f0500000382000003c3b03822ef683c3b0b752ef6801db0b75def6801db0b75017683c3b0b75def683c3b0b75
noncomputable def c1787trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xbb3b61d44e2ed1601e14f3eded1601e14f3e45bcb000076c2ded16000f4f3e45bcb00000c1e00005000f0ea22ed16000f4f3e0151601e14f3e
noncomputable def c1787trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23746081806) c1787trll c1787trlr
noncomputable def c1787trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x2ed1601db0efadef7b8761d44e45bcb000f0ee20151601db0efa0177b8761d44e2ef7b3b61d44edef7b3b61d44e000bb8761d44e2ef7b8761d44e
noncomputable def c1787trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xded1601e1d7c30151601e1d7c32ed1601e1d7c32ed16000ed7c3015163c3b0efa2ed163c3b0efaded163c3b0efaded16000ed7c3
noncomputable def c1787trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3919853473435386) c1787trrl c1787trrr
noncomputable def c1787tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25818044683342) c1787trl c1787trr
noncomputable def c1787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25735475170165) c1787tl c1787tr
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 5 0x8761d3b61d01e1d3c3b001db0000f0000ed876070000700000), (unpackWindows 17 4 5 0xda2de2a2dedef7b2ef7b0177b000bbb7978ded162ed160151645bcbdef682ef6801768000a80000500000), c1787t⟩
theorem c1787tlll_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787tlll.values = true := by
  decide +kernel
theorem c1787tllr_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787tllr.values = true := by
  decide +kernel
theorem c1787tll_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3838184639199796) c1787tlll c1787tllr (by decide +kernel) c1787tlll_closed c1787tllr_closed
theorem c1787tlrl_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787tlrl.values = true := by
  decide +kernel
theorem c1787tlrr_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787tlrr.values = true := by
  decide +kernel
theorem c1787tlr_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3922488073076129) c1787tlrl c1787tlrr (by decide +kernel) c1787tlrl_closed c1787tlrr_closed
theorem c1787tl_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3838184640154228) c1787tll c1787tlr (by decide +kernel) c1787tll_closed c1787tlr_closed
theorem c1787trll_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787trll.values = true := by
  decide +kernel
theorem c1787trlr_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787trlr.values = true := by
  decide +kernel
theorem c1787trl_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23746081806) c1787trll c1787trlr (by decide +kernel) c1787trll_closed c1787trlr_closed
theorem c1787trrl_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787trrl.values = true := by
  decide +kernel
theorem c1787trrr_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787trrr.values = true := by
  decide +kernel
theorem c1787trr_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3919853473435386) c1787trrl c1787trrr (by decide +kernel) c1787trrl_closed c1787trrr_closed
theorem c1787tr_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25818044683342) c1787trl c1787trr (by decide +kernel) c1787trl_closed c1787trr_closed
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 3) c1787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25735475170165) c1787tl c1787tr (by decide +kernel) c1787tl_closed c1787tr_closed
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 1096997377
noncomputable def c1788tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30034c30d303c403f130fc4cccc300c4c0cc000c00cf00333000f1
noncomputable def c1788tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03cf0cf30f33b3ccec00cf300e0c33b333200cc833320c03b30ce
noncomputable def c1788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1788tl c1788tr
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1788t⟩
theorem c1788tl_closed : every (GhostNGram.checkLocal c1788M c1788S 2) c1788tl.values = true := by
  decide +kernel
theorem c1788tr_closed : every (GhostNGram.checkLocal c1788M c1788S 2) c1788tr.values = true := by
  decide +kernel
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 2) c1788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1788tl c1788tr (by decide +kernel) c1788tl_closed c1788tr_closed
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 73037377
noncomputable def c1789tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xbb41d9762c72e8001d8528ba00076140000765d8500540007614000000006000005d871800001765c6010ba0007614
noncomputable def c1789tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa2e9765d8b10ba5d9762c72e9765d8b0bb45d9762c42e8765d8b1cba1d9762ca2e8765d8b00075d9762c
noncomputable def c1789tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1910076972) c1789tlll c1789tllr
noncomputable def c1789tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5432ec91d0000000ca0400030e32810000cb8ca050ba00002810170cbb2320002dd9766c01500000a068ba0000281
noncomputable def c1789tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa2e8765d6c50ba1d975b172e8765d6c4bb41d975b142e8001d6c5cba00075b1a2e8001d6c40071d975b1
noncomputable def c1789tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 804232656305) c1789tlrl c1789tlrr
noncomputable def c1789tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24697030856) c1789tll c1789tlr
noncomputable def c1789trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa8280003820150cbb25740029d91de1000b76477868ba5d975b1001d765d6c50ba5d975b172e9765d6c405400ec95d
noncomputable def c1789trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5d16000287800032ec716da1600028780029d9740e0000cbb0e08002800040e000b761d038002dd9740e
noncomputable def c1789trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1598398923650) c1789trll c1789trlr
noncomputable def c1789trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xe5b2ecbd2039603b2f4974580ecbd2da16cbb2f4805db2ec4460176cbb2e8800032ecbba017603b111b68580ecbd2
noncomputable def c1789trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb764b08d745b2eca5e000a764b08f685b2eca5eda1603b29780e580eca5e5d1603b29780e5b2eca5e
noncomputable def c1789trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599257627602) c1789trrl c1789trrr
noncomputable def c1789tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672058274) c1789trl c1789trr
noncomputable def c1789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 804330763697) c1789tl c1789tr
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1765cecbb2ec01d9761c0038000), (unpackWindows 12 3 5 0x17745d1cba2174001cba2c0e5ed0b2ed002a00028000), c1789t⟩
theorem c1789tlll_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tlll.values = true := by
  decide +kernel
theorem c1789tllr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tllr.values = true := by
  decide +kernel
theorem c1789tll_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1910076972) c1789tlll c1789tllr (by decide +kernel) c1789tlll_closed c1789tllr_closed
theorem c1789tlrl_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tlrl.values = true := by
  decide +kernel
theorem c1789tlrr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tlrr.values = true := by
  decide +kernel
theorem c1789tlr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 804232656305) c1789tlrl c1789tlrr (by decide +kernel) c1789tlrl_closed c1789tlrr_closed
theorem c1789tl_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24697030856) c1789tll c1789tlr (by decide +kernel) c1789tll_closed c1789tlr_closed
theorem c1789trll_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trll.values = true := by
  decide +kernel
theorem c1789trlr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trlr.values = true := by
  decide +kernel
theorem c1789trl_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1598398923650) c1789trll c1789trlr (by decide +kernel) c1789trll_closed c1789trlr_closed
theorem c1789trrl_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trrl.values = true := by
  decide +kernel
theorem c1789trrr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trrr.values = true := by
  decide +kernel
theorem c1789trr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599257627602) c1789trrl c1789trrr (by decide +kernel) c1789trrl_closed c1789trrr_closed
theorem c1789tr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672058274) c1789trl c1789trr (by decide +kernel) c1789trl_closed c1789trr_closed
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 804330763697) c1789tl c1789tr (by decide +kernel) c1789tl_closed c1789tr_closed
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 137037377
noncomputable def c1790tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00d30c3400f130cc4cf3100fc4c3cc33f30c0cc000c00cf003330c031
noncomputable def c1790tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30030f00c30cecffc8300e0f33b30f2cf3c83332cc0c803320fccb33f2
noncomputable def c1790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c1790tl c1790tr
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1790t⟩
theorem c1790tl_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790tl.values = true := by
  decide +kernel
theorem c1790tr_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790tr.values = true := by
  decide +kernel
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c1790tl c1790tr (by decide +kernel) c1790tl_closed c1790tr_closed
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 201037377
noncomputable def c1791tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c43ff0303300ccc0f3c033f0000c030f0033c00ff0
noncomputable def c1791tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3403cd30f340fcd30c34c0cd00fc40ff130034cccd
noncomputable def c1791tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1791tll c1791tlr
noncomputable def c1791trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc803f230fc80ff20ccc8c0f2cc0c8033230cc8ccf2
noncomputable def c1791trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f030f00c330303c0c3fce0c3383cce0cf383003
noncomputable def c1791tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1791trl c1791trr
noncomputable def c1791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1791tl c1791tr
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1791t⟩
theorem c1791tll_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tll.values = true := by
  decide +kernel
theorem c1791tlr_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tlr.values = true := by
  decide +kernel
theorem c1791tl_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1791tll c1791tlr (by decide +kernel) c1791tll_closed c1791tlr_closed
theorem c1791trl_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791trl.values = true := by
  decide +kernel
theorem c1791trr_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791trr.values = true := by
  decide +kernel
theorem c1791tr_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1791trl c1791trr (by decide +kernel) c1791trl_closed c1791trr_closed
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1791tl c1791tr (by decide +kernel) c1791tl_closed c1791tr_closed
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 393037377
noncomputable def c1792tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcc03330cccc30f30000c000c000f0033c0c0cc
noncomputable def c1792tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c34c00d3303400f1330c4c33133cc403f1
noncomputable def c1792tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1792tll c1792tlr
noncomputable def c1792trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f2cccc83f32cfcc80332000cb3032cf0c83332
noncomputable def c1792trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00c3cce0c00c3c0eccfcb3ff20c03830ce
noncomputable def c1792tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c1792trl c1792trr
noncomputable def c1792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c1792tl c1792tr
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1792t⟩
theorem c1792tll_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792tll.values = true := by
  decide +kernel
theorem c1792tlr_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792tlr.values = true := by
  decide +kernel
theorem c1792tl_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1792tll c1792tlr (by decide +kernel) c1792tll_closed c1792tlr_closed
theorem c1792trl_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792trl.values = true := by
  decide +kernel
theorem c1792trr_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792trr.values = true := by
  decide +kernel
theorem c1792tr_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c1792trl c1792trr (by decide +kernel) c1792trl_closed c1792trr_closed
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c1792tl c1792tr (by decide +kernel) c1792tl_closed c1792tr_closed
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 457037377
noncomputable def c1793tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c4c3cc33f300031303300ccc000c00cf000330cccc
noncomputable def c1793tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0d30034cc0d30c3403f130cc4cf31003c4000d
noncomputable def c1793tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c1793tll c1793tlr
noncomputable def c1793trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f2cccc83f32cfcc80332cc0c83c32cf0c83332
noncomputable def c1793trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c030f33800030c00c3c0eccfcb3ff20c03830ce
noncomputable def c1793tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c1793trl c1793trr
noncomputable def c1793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1793tl c1793tr
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1793t⟩
theorem c1793tll_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tll.values = true := by
  decide +kernel
theorem c1793tlr_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tlr.values = true := by
  decide +kernel
theorem c1793tl_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c1793tll c1793tlr (by decide +kernel) c1793tll_closed c1793tlr_closed
theorem c1793trl_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793trl.values = true := by
  decide +kernel
theorem c1793trr_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793trr.values = true := by
  decide +kernel
theorem c1793tr_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c1793trl c1793trr (by decide +kernel) c1793trl_closed c1793trr_closed
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1793tl c1793tr (by decide +kernel) c1793tl_closed c1793tr_closed
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 521037377
noncomputable def c1794tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c4c3cc33f300031303300ccc000c00cf000330cccc
noncomputable def c1794tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0d30034cc0d30c3400f1330c4c33133cc403f1
noncomputable def c1794tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c1794tll c1794tlr
noncomputable def c1794trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f2cccc83f32cfcc80332cc0c83c32cf0c83332
noncomputable def c1794trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c030c3383cce0c00c300eccfcb3ff2000383c0e
noncomputable def c1794tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c1794trl c1794trr
noncomputable def c1794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1794tl c1794tr
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1794t⟩
theorem c1794tll_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794tll.values = true := by
  decide +kernel
theorem c1794tlr_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794tlr.values = true := by
  decide +kernel
theorem c1794tl_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c1794tll c1794tlr (by decide +kernel) c1794tll_closed c1794tlr_closed
theorem c1794trl_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794trl.values = true := by
  decide +kernel
theorem c1794trr_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794trr.values = true := by
  decide +kernel
theorem c1794tr_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c1794trl c1794trr (by decide +kernel) c1794trl_closed c1794trr_closed
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1794tl c1794tr (by decide +kernel) c1794tl_closed c1794tr_closed
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 777037377
noncomputable def c1795tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03133330f3cc300c4f0cc000c00cf0303300ccc
noncomputable def c1795tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03230034c30dcc0c803f1003c4c0f1333c4c3f1
noncomputable def c1795tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c1795tll c1795tlr
noncomputable def c1795trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ecc038330eccc3bfcf20cccb3332fc3c8300e
noncomputable def c1795trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0cf30330f0cf3cce0c33b30ce0f3383033
noncomputable def c1795tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c1795trl c1795trr
noncomputable def c1795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1795tl c1795tr
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 5 3 2 0xfcc3300), c1795t⟩
theorem c1795tll_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tll.values = true := by
  decide +kernel
theorem c1795tlr_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tlr.values = true := by
  decide +kernel
theorem c1795tl_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c1795tll c1795tlr (by decide +kernel) c1795tll_closed c1795tlr_closed
theorem c1795trl_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795trl.values = true := by
  decide +kernel
theorem c1795trr_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795trr.values = true := by
  decide +kernel
theorem c1795tr_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c1795trl c1795trr (by decide +kernel) c1795trl_closed c1795trr_closed
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1795tl c1795tr (by decide +kernel) c1795tl_closed c1795tr_closed
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 841037377
noncomputable def c1796tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ccc33330f0cc0c33330cc033303cf0cf3c30cf0000c00cf0333c0c0cc
noncomputable def c1796tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f1303c4c0310ff333fcc003c40fccc3f3033cccf330fcccccf30cfcc
noncomputable def c1796tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c1796tlll c1796tllr
noncomputable def c1796tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c00d30c34cff103fc70ff130034c3f10cfc403f1c33c4ccf1c0fc733f1
noncomputable def c1796tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x332c0cc8f03233f373032fc0c803cdc0f34c0cd33c37cf0d33334c3cd
noncomputable def c1796tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c1796tlrl c1796tlrr
noncomputable def c1796tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1796tll c1796tlr
noncomputable def c1796trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f23f3c8ff320fccb3f32ffcc80f32c3cc8f3320cccb3332fccc8cf32
noncomputable def c1796trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3330e03c38c30e00c3b030e0cc38fff20c0383ff2ccfc8f3f2cffcb300e
noncomputable def c1796trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1796trll c1796trlr
noncomputable def c1796trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcecff3833cecf338fcceccf3b30ce3c33b3f0e33c383f0e0c3383cce
noncomputable def c1796trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccf3f3303ccf0f3333cccfc330cccc3c33cc0ccf033cf0cf3333
noncomputable def c1796trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c1796trrl c1796trrr
noncomputable def c1796tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200462) c1796trl c1796trr
noncomputable def c1796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1796tl c1796tr
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0x3f30ccc00), c1796t⟩
theorem c1796tlll_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796tlll.values = true := by
  decide +kernel
theorem c1796tllr_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796tllr.values = true := by
  decide +kernel
theorem c1796tll_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c1796tlll c1796tllr (by decide +kernel) c1796tlll_closed c1796tllr_closed
theorem c1796tlrl_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796tlrl.values = true := by
  decide +kernel
theorem c1796tlrr_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796tlrr.values = true := by
  decide +kernel
theorem c1796tlr_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c1796tlrl c1796tlrr (by decide +kernel) c1796tlrl_closed c1796tlrr_closed
theorem c1796tl_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1796tll c1796tlr (by decide +kernel) c1796tll_closed c1796tlr_closed
theorem c1796trll_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796trll.values = true := by
  decide +kernel
theorem c1796trlr_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796trlr.values = true := by
  decide +kernel
theorem c1796trl_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1796trll c1796trlr (by decide +kernel) c1796trll_closed c1796trlr_closed
theorem c1796trrl_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796trrl.values = true := by
  decide +kernel
theorem c1796trrr_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796trrr.values = true := by
  decide +kernel
theorem c1796trr_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c1796trrl c1796trrr (by decide +kernel) c1796trrl_closed c1796trrr_closed
theorem c1796tr_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200462) c1796trl c1796trr (by decide +kernel) c1796trl_closed c1796trr_closed
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1796tl c1796tr (by decide +kernel) c1796tl_closed c1796tr_closed
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 1033037377
noncomputable def c1797tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f30cccc30f30c0cc000c00cf0003300ccc
noncomputable def c1797tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c34c00d3303400f1330c4c33133cc403f1
noncomputable def c1797tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1797tll c1797tlr
noncomputable def c1797trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3c83f32cfcc83332cc0cb3c3200ccb3332
noncomputable def c1797trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cc3cce0c0cc3c0eccfcb3ff20c03830ce
noncomputable def c1797tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c1797trl c1797trr
noncomputable def c1797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c1797tl c1797tr
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1797t⟩
theorem c1797tll_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797tll.values = true := by
  decide +kernel
theorem c1797tlr_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797tlr.values = true := by
  decide +kernel
theorem c1797tl_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1797tll c1797tlr (by decide +kernel) c1797tll_closed c1797tlr_closed
theorem c1797trl_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797trl.values = true := by
  decide +kernel
theorem c1797trr_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797trr.values = true := by
  decide +kernel
theorem c1797tr_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c1797trl c1797trr (by decide +kernel) c1797trl_closed c1797trr_closed
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c1797tl c1797tr (by decide +kernel) c1797tl_closed c1797tr_closed
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 1097037377
noncomputable def c1798tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf1303c40cf133cc4cc3130cc400f133f30cccc30f30c0cc000c00cf003330c031
noncomputable def c1798tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x332cc0cb3c3230f340ccd33334cfcd00334c30d33c34c00d30fc4cff133034c0cd
noncomputable def c1798tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1798tll c1798tlr
noncomputable def c1798trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0eccc383f0ecf03b300e0f038330ecffcb3cf2ccfcb3f32cccc83f32cc3c8300e
noncomputable def c1798trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf3f330cccf3c3300ccf3333cc0cf3fce0c0cf3ccecc3383cceccf383c33
noncomputable def c1798tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1798trl c1798trr
noncomputable def c1798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1798tl c1798tr
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1798t⟩
theorem c1798tll_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tll.values = true := by
  decide +kernel
theorem c1798tlr_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tlr.values = true := by
  decide +kernel
theorem c1798tl_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1798tll c1798tlr (by decide +kernel) c1798tll_closed c1798tlr_closed
theorem c1798trl_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798trl.values = true := by
  decide +kernel
theorem c1798trr_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798trr.values = true := by
  decide +kernel
theorem c1798tr_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1798trl c1798trr (by decide +kernel) c1798trl_closed c1798trr_closed
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1798tl c1798tr (by decide +kernel) c1798tl_closed c1798tr_closed
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 1161037377
noncomputable def c1799tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf31003c4cc3133f30c03130cc40ccc3333003f0000c00cf030330c3cc
noncomputable def c1799tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33334c3cd03c34cf0d30334cc0d00c34c00d03fc4000d03034c30d
noncomputable def c1799tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1799tll c1799tlr
noncomputable def c1799trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff20c03b3cf2003cb30f2ccfcb33320fcc80332cc0cb3c320cccb3f32
noncomputable def c1799trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc3f330c0cc0c330f0cc33ce0ff380cce0033830ce0f3380033
noncomputable def c1799tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c1799trl c1799trr
noncomputable def c1799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1799tl c1799tr
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1799t⟩
theorem c1799tll_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799tll.values = true := by
  decide +kernel
theorem c1799tlr_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799tlr.values = true := by
  decide +kernel
theorem c1799tl_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1799tll c1799tlr (by decide +kernel) c1799tll_closed c1799tlr_closed
theorem c1799trl_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799trl.values = true := by
  decide +kernel
theorem c1799trr_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799trr.values = true := by
  decide +kernel
theorem c1799tr_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c1799trl c1799trr (by decide +kernel) c1799trl_closed c1799trr_closed
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1799tl c1799tr (by decide +kernel) c1799tl_closed c1799tr_closed
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 73077377
noncomputable def c1800tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca0400030e328144d403b215113542ee85401500000a040005dd56140150c85dd300540007614000000006000005587180000076558500543a1774c
noncomputable def c1800tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a2676554cca89ddd5533000b0bbaa88a899d90baa2a277742ea8002800040e000b561d03800032ac3820150eab2674a8280003820000eab0e0800280ecaa2
noncomputable def c1800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22601714077) c1800tl c1800tr
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x3a17642f7754ecaddd03b210bb9d5632ac01d9561c0038000), (unpackWindows 4 3 5 0x2a2602a00028000), c1800t⟩
theorem c1800tl_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800tl.values = true := by
  decide +kernel
theorem c1800tr_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800tr.values = true := by
  decide +kernel
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22601714077) c1800tl c1800tr (by decide +kernel) c1800tl_closed c1800tr_closed
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 137077377
noncomputable def c1801tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cf400f100fc4c03d03330cccc000c00cf030330c031
noncomputable def c1801tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc30f33b3003cc30c300e00cc83332cccc830ce
noncomputable def c1801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1801tl c1801tr
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1801t⟩
theorem c1801tl_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tl.values = true := by
  decide +kernel
theorem c1801tr_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tr.values = true := by
  decide +kernel
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1801tl c1801tr (by decide +kernel) c1801tl_closed c1801tr_closed
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 393077377
noncomputable def c1802tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcccc30f3000cc303300ccc33030c30c000c00cf030030cf0c
noncomputable def c1802tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3d0c0c8c03d330f4c33d33cc400f1300c4cc3130cc403f1
noncomputable def c1802tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53196) c1802tll c1802tlr
noncomputable def c1802trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f2cffcb3f32cc3cb3cf20cccb33320f0cb3c3200cc83f32
noncomputable def c1802trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333c3cff0f3f03cc30f3cc3cc00f3c030f03830ce0f33b3303
noncomputable def c1802tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1802trl c1802trr
noncomputable def c1802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1802tl c1802tr
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1802t⟩
theorem c1802tll_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802tll.values = true := by
  decide +kernel
theorem c1802tlr_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802tlr.values = true := by
  decide +kernel
theorem c1802tl_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53196) c1802tll c1802tlr (by decide +kernel) c1802tll_closed c1802tlr_closed
theorem c1802trl_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802trl.values = true := by
  decide +kernel
theorem c1802trr_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802trr.values = true := by
  decide +kernel
theorem c1802tr_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1802trl c1802trr (by decide +kernel) c1802trl_closed c1802trr_closed
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1802tl c1802tr (by decide +kernel) c1802tl_closed c1802tr_closed
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 457077377
noncomputable def c1803tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33d003c403f1300f40ccc000c00cf030330c031
noncomputable def c1803tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf30f3003cc30c30ce00cc833320c0383cce
noncomputable def c1803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1803tl c1803tr
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1803t⟩
theorem c1803tl_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tl.values = true := by
  decide +kernel
theorem c1803tr_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tr.values = true := by
  decide +kernel
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1803tl c1803tr (by decide +kernel) c1803tl_closed c1803tr_closed
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 713077377
noncomputable def c1804tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x150d86657117780f0a6445f4d6b60b117d65ad82c45f50cb60b0000665981445f403b60b005400078140000000060000066071800000786605117d1dad82c
noncomputable def c1804tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x45f4d6c174517d65b05d101512cc2e7517d00f05d145f476c174400000032810001038ca05177c332a6445ded6c2991177e5b0a6401500000a040544330b9d
noncomputable def c1804tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1200340273764) c1804tll c1804tlr
noncomputable def c1804trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbe96001db0afa580ed6c22a2e78534f8a8bb614d3e2a2f99534f8002e60740e000a03c32880004b303822a0a0000e080004330382000a0001038002c332ca2
noncomputable def c1804trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa8bb6197c32a2f9965f0ca8bb5b0cea2a2f96c33a8a8b9e197c3be967865b2afa5b6196cabe96d6b5b0afa5e5ad6c2be970cb5b08a8b9db0cea
noncomputable def c1804tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3274272593602) c1804trl c1804trr
noncomputable def c1804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1201855997393) c1804tl c1804tr
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x332cb6193c330cca5984330cb60d6c0ed800f0865b96b5ad69dad01db981c0038000), (unpackWindows 5 3 5 0x22fa2a2e02a00028000), c1804t⟩
theorem c1804tll_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804tll.values = true := by
  decide +kernel
theorem c1804tlr_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804tlr.values = true := by
  decide +kernel
theorem c1804tl_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1200340273764) c1804tll c1804tlr (by decide +kernel) c1804tll_closed c1804tlr_closed
theorem c1804trl_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804trl.values = true := by
  decide +kernel
theorem c1804trr_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804trr.values = true := by
  decide +kernel
theorem c1804tr_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3274272593602) c1804trl c1804trr (by decide +kernel) c1804trl_closed c1804trr_closed
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1201855997393) c1804tl c1804tr (by decide +kernel) c1804tl_closed c1804tr_closed
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
