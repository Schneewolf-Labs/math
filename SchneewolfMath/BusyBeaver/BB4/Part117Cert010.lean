import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part117
noncomputable def c1261M : Machine 4 := unpackMachine4 15011273257
noncomputable def c1261tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xeb5e6d00080001a3813b8003e3dbbd000014340020003c35002601d79b413d8003af0003601d6bc277780001800000000060004680001803dde000d1500000003201
noncomputable def c1261tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x98003be3000e3ad6fcc07b80757d7bbe20002eac0000ebcdcf002601f377c13b800078f000001e264df1b8000383b9ce0000e0e373800038300015af0e0cf77800a8a3
noncomputable def c1261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 993076970371) c1261tl c1261tr
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1d6a01d40018000), (unpackWindows 12 3 5 0x4eef8dc07b8013bbe27bbe373dce739ce001c0020000), c1261t⟩
theorem c1261tl_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tl.values = true := by
  decide +kernel
theorem c1261tr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tr.values = true := by
  decide +kernel
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 993076970371) c1261tl c1261tr (by decide +kernel) c1261tl_closed c1261tr_closed
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 15011273457
noncomputable def c1262tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3ddf1ad6b5aa83ddf1002b5aa83ddf1056b5aa83ddf100000aa800000000001800008d0000018004eef000001803ddf100015aa8
noncomputable def c1262tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xfb002b5af001eff00015af00001b00075af001eefad6b54d401eef000154d401eef002b54d401eef056b54d40027b00003af0
noncomputable def c1262tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34011846030548) c1262tlll c1262tllr
noncomputable def c1262tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3dde90000050d01effad6b5af000000000032010001bad6b5af00001b056b5af0000fb056b5af001eff056b5af0000fbad6b5af0
noncomputable def c1262tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3dde9002b55553dde9000005553dde90001555501eef056b5e450027700003e3d01eef00015e4501eef002b5e4501eefad6b5e45
noncomputable def c1262tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 17179884597) c1262tlrl c1262tlrr
noncomputable def c1262tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34080568335088) c1262tll c1262tlr
noncomputable def c1262trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xf7056b5e7d00007ad6b5e6d000f7002b5e7d00007056b5e6d3dde9ad6b55550001300075e6d0000000eb5e6d00000ad6b5e6d
noncomputable def c1262trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1eef002aa8a700000ad6bcd9f01eef0000a8a7002770000078f000040000068e000001d6bc38300000ad6bc3830000000078993
noncomputable def c1262trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1063766417021) c1262trll c1262trlr
noncomputable def c1262trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x7ad6b5bf30000700eb5bf300007056b5bf300007ad6bcddf000130007cddf00007056bcddf0001300003be3000f7056b57d7000f7000757d7000f7002b57d7000f7ad6bcfbf01eefad6aa8a7000f7002bcfbf000f7056bcfbf0000000ebcdcf000f7ad6b57d7
noncomputable def c1262tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34011936893095) c1262trl c1262trr
noncomputable def c1262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1088417818170709) c1262tl c1262tr
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0xad6b5056b500eb5002b500075000150000300000), (unpackWindows 7 4 5 0x277000f70001301eef000070000400000), c1262t⟩
theorem c1262tlll_closed : every (GhostNGram.checkLocal c1262M c1262S 3) c1262tlll.values = true := by
  decide +kernel
theorem c1262tllr_closed : every (GhostNGram.checkLocal c1262M c1262S 3) c1262tllr.values = true := by
  decide +kernel
theorem c1262tll_closed : every (GhostNGram.checkLocal c1262M c1262S 3) c1262tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34011846030548) c1262tlll c1262tllr (by decide +kernel) c1262tlll_closed c1262tllr_closed
theorem c1262tlrl_closed : every (GhostNGram.checkLocal c1262M c1262S 3) c1262tlrl.values = true := by
  decide +kernel
theorem c1262tlrr_closed : every (GhostNGram.checkLocal c1262M c1262S 3) c1262tlrr.values = true := by
  decide +kernel
theorem c1262tlr_closed : every (GhostNGram.checkLocal c1262M c1262S 3) c1262tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 17179884597) c1262tlrl c1262tlrr (by decide +kernel) c1262tlrl_closed c1262tlrr_closed
theorem c1262tl_closed : every (GhostNGram.checkLocal c1262M c1262S 3) c1262tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34080568335088) c1262tll c1262tlr (by decide +kernel) c1262tll_closed c1262tlr_closed
theorem c1262trll_closed : every (GhostNGram.checkLocal c1262M c1262S 3) c1262trll.values = true := by
  decide +kernel
theorem c1262trlr_closed : every (GhostNGram.checkLocal c1262M c1262S 3) c1262trlr.values = true := by
  decide +kernel
theorem c1262trl_closed : every (GhostNGram.checkLocal c1262M c1262S 3) c1262trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1063766417021) c1262trll c1262trlr (by decide +kernel) c1262trll_closed c1262trlr_closed
theorem c1262trr_closed : every (GhostNGram.checkLocal c1262M c1262S 3) c1262trr.values = true := by
  decide +kernel
theorem c1262tr_closed : every (GhostNGram.checkLocal c1262M c1262S 3) c1262tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34011936893095) c1262trl c1262trr (by decide +kernel) c1262trl_closed c1262trr_closed
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 3) c1262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1088417818170709) c1262tl c1262tr (by decide +kernel) c1262tl_closed c1262tr_closed
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 15011273477
noncomputable def c1263tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x76ac19b4a607aa400336407ea400336401acc0034248762400006000000000060008240000600622400006003a2c0000600
noncomputable def c1263tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0xf04da586887aa5aa56a787ea5aa56a7872fc00376847aa4da56a7876ad2b54a6072b52b54a6076f4003626c7ea4da56a78
noncomputable def c1263tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7882365684320) c1263tlll c1263tllr
noncomputable def c1263tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x7ac4003202572fdaa5770c000000308010010003202576f5aa576d400541a16eb8003d2c36eb876f4da576d472fcda5770c
noncomputable def c1263tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x7aecda53cad72fc19b30a576f52b530a572fd2b530a500010b74c557eec00320251a74003242d00021b72c3d76f419b30a5
noncomputable def c1263tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8447127134245) c1263tlrl c1263tlrr
noncomputable def c1263tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1032312948360) c1263tll c1263tlr
noncomputable def c1263trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x7eec000120e001d2c35d050010000120e7ac4000120e0ee5aa544b57aedaa53cad7eedaa53cad0ee4da544b500341a15ccd
noncomputable def c1263trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x10ae2a371a74000160f00001901a1300021ae1e1f0001b960e037eec19b7a967aed2b57a967eed2b57a960001ba60e03
noncomputable def c1263trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8447153896086) c1263trll c1263trlr
noncomputable def c1263trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x1d2a282e776f419052c70ee41a17edf0ee52c37edf001d0b7729b001d0b7725b001e1b7725b00341926677001e1b7729b
noncomputable def c1263trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0xee5a985aff7aeda9856f77eeda9856f70ee4d985aff7aecd9856f772fc19052ef76f529e52ef72fd29e52ef7eecd9856f7
noncomputable def c1263trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8174422741743) c1263trrl c1263trrr
noncomputable def c1263tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 13958855235) c1263trl c1263trr
noncomputable def c1263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8722233769133) c1263tl c1263tr
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 2 7 0x4b0e1b742dd2b56a94da5068419b000c000), (unpackWindows 11 2 7 0x1cbf76f5fbb7aec3b97ac469d00340070010000), c1263t⟩
theorem c1263tlll_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tlll.values = true := by
  decide +kernel
theorem c1263tllr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tllr.values = true := by
  decide +kernel
theorem c1263tll_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7882365684320) c1263tlll c1263tllr (by decide +kernel) c1263tlll_closed c1263tllr_closed
theorem c1263tlrl_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tlrl.values = true := by
  decide +kernel
theorem c1263tlrr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tlrr.values = true := by
  decide +kernel
theorem c1263tlr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8447127134245) c1263tlrl c1263tlrr (by decide +kernel) c1263tlrl_closed c1263tlrr_closed
theorem c1263tl_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1032312948360) c1263tll c1263tlr (by decide +kernel) c1263tll_closed c1263tlr_closed
theorem c1263trll_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263trll.values = true := by
  decide +kernel
theorem c1263trlr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263trlr.values = true := by
  decide +kernel
theorem c1263trl_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8447153896086) c1263trll c1263trlr (by decide +kernel) c1263trll_closed c1263trlr_closed
theorem c1263trrl_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263trrl.values = true := by
  decide +kernel
theorem c1263trrr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263trrr.values = true := by
  decide +kernel
theorem c1263trr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8174422741743) c1263trrl c1263trrr (by decide +kernel) c1263trrl_closed c1263trrr_closed
theorem c1263tr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 13958855235) c1263trl c1263trr (by decide +kernel) c1263trl_closed c1263trr_closed
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8722233769133) c1263tl c1263tr (by decide +kernel) c1263tl_closed c1263tr_closed
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 16291433217
noncomputable def c1264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccf3f3ccf330ccf333fccf00203370cd030403030c3c01c30403e
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1264t⟩
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  decide +kernel
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 16291593217
noncomputable def c1265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3040cdc337c0100c0c3000040c1
noncomputable def c1265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccf3300f8333cccff33
noncomputable def c1265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1265tl c1265tr
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1265t⟩
theorem c1265tl_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tl.values = true := by
  decide +kernel
theorem c1265tr_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tr.values = true := by
  decide +kernel
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1265tl c1265tr (by decide +kernel) c1265tl_closed c1265tr_closed
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 16291753217
noncomputable def c1266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80cdc3340c100c0c30f0070c1
noncomputable def c1266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccf3300f8333cccff33
noncomputable def c1266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1266tl c1266tr
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1266t⟩
theorem c1266tl_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tl.values = true := by
  decide +kernel
theorem c1266tr_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tr.values = true := by
  decide +kernel
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1266tl c1266tr (by decide +kernel) c1266tl_closed c1266tr_closed
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 16291913217
noncomputable def c1267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e03370cdc0080c100c0c30f0070c1
noncomputable def c1267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffccccf3f3cf33330cfc330cccf33
noncomputable def c1267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1267tl c1267tr
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1267t⟩
theorem c1267tl_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tl.values = true := by
  decide +kernel
theorem c1267tr_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tr.values = true := by
  decide +kernel
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1267tl c1267tr (by decide +kernel) c1267tl_closed c1267tr_closed
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 16292233217
noncomputable def c1268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccdc00b0cdf3040cd33340c1c307c3000c0c30f004cc1
noncomputable def c1268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff0fc33fccfff3333cf333c0f83333ccfcf3
noncomputable def c1268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1268tl c1268tr
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1268t⟩
theorem c1268tl_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tl.values = true := by
  decide +kernel
theorem c1268tr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tr.values = true := by
  decide +kernel
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1268tl c1268tr (by decide +kernel) c1268tl_closed c1268tr_closed
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 16292393217
noncomputable def c1269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f0ff00200f8333f0040c100c0c3030040cd
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1269t⟩
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  decide +kernel
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 16292553217
noncomputable def c1270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c02c008c0233340cdc337ccd33040c1c307c3000c0c30f007cc1
noncomputable def c1270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0cffcf3f0ff33ffccf3333ccfc3ec0f8c3e0ccccf3
noncomputable def c1270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1270tl c1270tr
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1270t⟩
theorem c1270tl_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tl.values = true := by
  decide +kernel
theorem c1270tr_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tr.values = true := by
  decide +kernel
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1270tl c1270tr (by decide +kernel) c1270tl_closed c1270tr_closed
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 16292713217
noncomputable def c1271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc3f30cfc330ccc0cdc00bc0100c0c30030403e
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1271t⟩
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271t.values = true := by
  decide +kernel
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 16293033217
noncomputable def c1272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccf3f3ccf330ccf333fccf03203370cd030403030c3c01c30403e
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1272t⟩
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  decide +kernel
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 16293193217
noncomputable def c1273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c10337c0100c0c3030040c1
noncomputable def c1273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccf3300f8333cccff33
noncomputable def c1273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1273tl c1273tr
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1273t⟩
theorem c1273tl_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tl.values = true := by
  decide +kernel
theorem c1273tr_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tr.values = true := by
  decide +kernel
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1273tl c1273tr (by decide +kernel) c1273tl_closed c1273tr_closed
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 16293353217
noncomputable def c1274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203370cdc0c80c100c0c30f0070c1
noncomputable def c1274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccf3300f8333cccff33
noncomputable def c1274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1274tl c1274tr
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1274t⟩
theorem c1274tl_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tl.values = true := by
  decide +kernel
theorem c1274tr_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tr.values = true := by
  decide +kernel
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1274tl c1274tr (by decide +kernel) c1274tl_closed c1274tr_closed
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 16293513217
noncomputable def c1275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e03370cdc0c80c100c0c30f0070c1
noncomputable def c1275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccf33f0cc333cccff33
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1275t⟩
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tl.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tr.values = true := by
  decide +kernel
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 16293993217
noncomputable def c1276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3307cc103340c100c0c30f0070c1
noncomputable def c1276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffccccf3f3cf33300fb03e0cccf33
noncomputable def c1276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1276tl c1276tr
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1276t⟩
theorem c1276tl_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tl.values = true := by
  decide +kernel
theorem c1276tr_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tr.values = true := by
  decide +kernel
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1276tl c1276tr (by decide +kernel) c1276tl_closed c1276tr_closed
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 16294313217
noncomputable def c1277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f0fc03e0ccccf303040cd00c0c30f007032
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1277t⟩
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277t.values = true := by
  decide +kernel
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 17571433217
noncomputable def c1278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3307cc103340c100c303030c30c1
noncomputable def c1278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffccccf3f3cf33300fb03e0cccf33
noncomputable def c1278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1278tl c1278tr
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1278t⟩
theorem c1278tl_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tl.values = true := by
  decide +kernel
theorem c1278tr_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tr.values = true := by
  decide +kernel
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1278tl c1278tr (by decide +kernel) c1278tl_closed c1278tr_closed
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 17571593217
noncomputable def c1279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3040cdc33700100c0c3000040c1
noncomputable def c1279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccf3300f8333cccff33
noncomputable def c1279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1279tl c1279tr
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1279t⟩
theorem c1279tl_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tl.values = true := by
  decide +kernel
theorem c1279tr_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tr.values = true := by
  decide +kernel
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1279tl c1279tr (by decide +kernel) c1279tl_closed c1279tr_closed
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 17571753217
noncomputable def c1280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b0cd000b0c100c0c3003040cd
noncomputable def c1280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccf3300f8333cccff33
noncomputable def c1280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1280tl c1280tr
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1280t⟩
theorem c1280tl_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tl.values = true := by
  decide +kernel
theorem c1280tr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tr.values = true := by
  decide +kernel
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1280tl c1280tr (by decide +kernel) c1280tl_closed c1280tr_closed
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 17571913217
noncomputable def c1281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c337c0200fb0c100c0c3003040cd
noncomputable def c1281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccf33f0cc333cccff33
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1281t⟩
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tl.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tr.values = true := by
  decide +kernel
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 17572393217
noncomputable def c1282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f0340cd300800d00c0c300304c0d
noncomputable def c1282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fc33300ccc33f0cccf3
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1282t⟩
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tl.values = true := by
  decide +kernel
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tr.values = true := by
  decide +kernel
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 17572713217
noncomputable def c1283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc33333ccc3f0337c0200c0c30030403e
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1283t⟩
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  decide +kernel
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 17573193217
noncomputable def c1284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3040cdc337c0100c0c3030040c1
noncomputable def c1284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccf3300f8333cccff33
noncomputable def c1284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1284tl c1284tr
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1284t⟩
theorem c1284tl_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tl.values = true := by
  decide +kernel
theorem c1284tr_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tr.values = true := by
  decide +kernel
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1284tl c1284tr (by decide +kernel) c1284tl_closed c1284tr_closed
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 17573353217
noncomputable def c1285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00f833333cc0cd00c0c300307c32
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1285t⟩
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  decide +kernel
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 17573513217
noncomputable def c1286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc330ccccf30337c3200c0c30030403e
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1286t⟩
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  decide +kernel
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 21411273277
noncomputable def c1287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c10337ccc00c0c3033300c1
noncomputable def c1287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccf33c0f8333cccff33
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1287t⟩
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tl.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tr.values = true := by
  decide +kernel
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 21411273357
noncomputable def c1288tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x44f696d640000000c8062d8d2dda34001e002e910007d2d9a4401e200768d22d8801da3400000000600044800018000014b64600078d2dda34
noncomputable def c1288tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x94b65238003dbb4b457c5b6ed2d14002000048e00016cd2cf400383b4b450008000e49400252da925000005d2cf5f1683b4b45
noncomputable def c1288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 95564289) c1288tll c1288tlr
noncomputable def c1288trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e2002db4c0f8f696cb7001e000e32c007d2da8cb00016d49e4c0007696c9f00019a58e0c0f8800058f000001c9e4cf168000eaf
noncomputable def c1288trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6c5bda5bbdcf16f696ee703e3da59badb168000ef7000f6cd236df1683b48db8b620075b4e2d8d2dd6d3000e05d236df16dbb48db
noncomputable def c1288tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32433346259) c1288trl c1288trr
noncomputable def c1288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48849795) c1288tl c1288tr
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa5ba007696d52d9ed2d6ed01da5b3402e8002c0018000), (unpackWindows 8 3 5 0x3e316c4078800f7c5a001c0020000), c1288t⟩
theorem c1288tll_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tll.values = true := by
  decide +kernel
theorem c1288tlr_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tlr.values = true := by
  decide +kernel
theorem c1288tl_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 95564289) c1288tll c1288tlr (by decide +kernel) c1288tll_closed c1288tlr_closed
theorem c1288trl_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288trl.values = true := by
  decide +kernel
theorem c1288trr_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288trr.values = true := by
  decide +kernel
theorem c1288tr_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32433346259) c1288trl c1288trr (by decide +kernel) c1288trl_closed c1288trr_closed
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48849795) c1288tl c1288tr (by decide +kernel) c1288tl_closed c1288tr_closed
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 21411273377
noncomputable def c1289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334fcc0304ff000c0c3033c0ccc
noncomputable def c1289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccf300f833e0cccff3
noncomputable def c1289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1289tl c1289tr
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1289t⟩
theorem c1289tl_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tl.values = true := by
  decide +kernel
theorem c1289tr_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tr.values = true := by
  decide +kernel
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1289tl c1289tr (by decide +kernel) c1289tl_closed c1289tr_closed
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 21411273577
noncomputable def c1290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3fe0ccccf303040cd00c0c3033f003e
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1290t⟩
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  decide +kernel
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 22691273217
noncomputable def c1291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340cd33343cd33c0ff000c0c303cc00c1
noncomputable def c1291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3fcff30cf833333cfc3f
noncomputable def c1291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1291tl c1291tr
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1291t⟩
theorem c1291tl_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tl.values = true := by
  decide +kernel
theorem c1291tr_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tr.values = true := by
  decide +kernel
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1291tl c1291tr (by decide +kernel) c1291tl_closed c1291tr_closed
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 23971273237
noncomputable def c1292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cc1f3040cdf0300c100c303030c30c1
noncomputable def c1292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fff3333cfcf30ccf333c0f8cfef3f8f33
noncomputable def c1292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1292tl c1292tr
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1292t⟩
theorem c1292tl_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tl.values = true := by
  decide +kernel
theorem c1292tr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tr.values = true := by
  decide +kernel
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1292tl c1292tr (by decide +kernel) c1292tl_closed c1292tr_closed
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 23971273297
noncomputable def c1293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fb0cd00f8cfe03070c100c0c30f0300cd
noncomputable def c1293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffccccf3f3cf33330cfc330cccf33
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1293t⟩
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tl.values = true := by
  decide +kernel
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tr.values = true := by
  decide +kernel
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 23971273337
noncomputable def c1294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc3f00f8cfe0ccfc0c030400c00c0c3030300cd
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1294t⟩
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  decide +kernel
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 23971273537
noncomputable def c1295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00c1f3f03fc3ff3c3c03f03f000c0c3030f0cfc
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33ccff3f0fc3fe3ff80fe033403e33f8333
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1295t⟩
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tl.values = true := by
  decide +kernel
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 1059273237
noncomputable def c1296tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfc00f0c3c0cf00cc333000c303030c0f30
noncomputable def c1296tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf300ccc330ccc0c3330c003300c3030f0c
noncomputable def c1296tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c1296tll c1296tlr
noncomputable def c1296trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf34fc103370cd33043c13f300c1c3073c1
noncomputable def c1296trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf3fe0ccf33303fb0fec0f833eccf83fe
noncomputable def c1296tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1296trl c1296trr
noncomputable def c1296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1296tl c1296tr
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1296t⟩
theorem c1296tll_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tll.values = true := by
  decide +kernel
theorem c1296tlr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tlr.values = true := by
  decide +kernel
theorem c1296tl_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c1296tll c1296tlr (by decide +kernel) c1296tll_closed c1296tlr_closed
theorem c1296trl_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296trl.values = true := by
  decide +kernel
theorem c1296trr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296trr.values = true := by
  decide +kernel
theorem c1296tr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1296trl c1296trr (by decide +kernel) c1296trl_closed c1296trr_closed
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1296tl c1296tr (by decide +kernel) c1296tl_closed c1296tr_closed
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 1059273257
noncomputable def c1297tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x10eb4ba0b0043806e82c830e01ba0b00000dcb180000000006000438000180830e000060000025cb180
noncomputable def c1297tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c18000dc7400039632010008000dc760c3a5cb4c0010e372d3020c38dcb4c0010e972d3000000003201
noncomputable def c1297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2251549763628) c1297tll c1297tlr
noncomputable def c1297trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8372ce38002000038e3c180000e3887839696393c18e5a5c74878000363961e0000d8e58783969639
noncomputable def c1297trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x61e0b4b96cd878006e5b321e0b4b96cc0002d2e5933c18372ce98f0625cb3a6000001b964c878006e5b3
noncomputable def c1297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 576500622) c1297trl c1297trr
noncomputable def c1297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 597071645) c1297tl c1297tr
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xb4b803725cb1b96e5a40018000), (unpackWindows 7 3 5 0xc3c08781e0c830e021c0020000), c1297t⟩
theorem c1297tll_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tll.values = true := by
  decide +kernel
theorem c1297tlr_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tlr.values = true := by
  decide +kernel
theorem c1297tl_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2251549763628) c1297tll c1297tlr (by decide +kernel) c1297tll_closed c1297tlr_closed
theorem c1297trl_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297trl.values = true := by
  decide +kernel
theorem c1297trr_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297trr.values = true := by
  decide +kernel
theorem c1297tr_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 576500622) c1297trl c1297trr (by decide +kernel) c1297trl_closed c1297trr_closed
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 597071645) c1297tl c1297tr (by decide +kernel) c1297tl_closed c1297tr_closed
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 1059433277
noncomputable def c1298tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3030cf00fc0ff03cc00f000c0c300cc30f0
noncomputable def c1298tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c133303cc3c300ccc330fcc
noncomputable def c1298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c1298tll c1298tlr
noncomputable def c1298trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2cf0b302030b0c2000b002c3343cdcf34302
noncomputable def c1298trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf3fe0ccf33303fb0fec0f833eccf83fe
noncomputable def c1298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1298trl c1298trr
noncomputable def c1298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1298tl c1298tr
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1298t⟩
theorem c1298tll_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tll.values = true := by
  decide +kernel
theorem c1298tlr_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tlr.values = true := by
  decide +kernel
theorem c1298tl_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c1298tll c1298tlr (by decide +kernel) c1298tll_closed c1298tlr_closed
theorem c1298trl_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298trl.values = true := by
  decide +kernel
theorem c1298trr_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298trr.values = true := by
  decide +kernel
theorem c1298tr_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1298trl c1298trr (by decide +kernel) c1298trl_closed c1298trr_closed
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1298tl c1298tr (by decide +kernel) c1298tl_closed c1298tr_closed
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 1059593277
noncomputable def c1299tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc330ff03030f0c03c30f000c0c303cc0cf0
noncomputable def c1299tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d03373c13f0400d03070c13f300010c043c1
noncomputable def c1299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1299tll c1299tlr
noncomputable def c1299trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c200f80c2c3083c2c0083020f373cd000b302
noncomputable def c1299trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccc033c0cc333c3f83fe0cfb33e03fb3fe
noncomputable def c1299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1299trl c1299trr
noncomputable def c1299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1299tl c1299tr
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1299t⟩
theorem c1299tll_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tll.values = true := by
  decide +kernel
theorem c1299tlr_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tlr.values = true := by
  decide +kernel
theorem c1299tl_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1299tll c1299tlr (by decide +kernel) c1299tll_closed c1299tlr_closed
theorem c1299trl_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299trl.values = true := by
  decide +kernel
theorem c1299trr_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299trr.values = true := by
  decide +kernel
theorem c1299tr_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1299trl c1299trr (by decide +kernel) c1299trl_closed c1299trr_closed
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1299tl c1299tr (by decide +kernel) c1299tl_closed c1299tr_closed
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 1059753277
noncomputable def c1300tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330ff03030f0c03c30f000c0c303cc0cf0
noncomputable def c1300tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdcf04fc103370c13330fcc03043c1
noncomputable def c1300tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c1300tll c1300tlr
noncomputable def c1300trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfb0c20f0b3c20c0b302cf34002c0080c2
noncomputable def c1300trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33cff8333cccf0fe0cfb33e03f83fe
noncomputable def c1300tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1300trl c1300trr
noncomputable def c1300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1300tl c1300tr
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1300t⟩
theorem c1300tll_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tll.values = true := by
  decide +kernel
theorem c1300tlr_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tlr.values = true := by
  decide +kernel
theorem c1300tl_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c1300tll c1300tlr (by decide +kernel) c1300tll_closed c1300tlr_closed
theorem c1300trl_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300trl.values = true := by
  decide +kernel
theorem c1300trr_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300trr.values = true := by
  decide +kernel
theorem c1300tr_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1300trl c1300trr (by decide +kernel) c1300trl_closed c1300trr_closed
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1300tl c1300tr (by decide +kernel) c1300tl_closed c1300tr_closed
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 1060233277
noncomputable def c1301tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c33c0ff030300f000c0c303cc30f0
noncomputable def c1301tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c1c330ccc3f330c1
noncomputable def c1301tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1301tll c1301tlr
noncomputable def c1301trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ec30b3c200fb002c3343cdcf37302
noncomputable def c1301trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333cccc3feccf80fec3fb3fe
noncomputable def c1301tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1301trl c1301trr
noncomputable def c1301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1301tl c1301tr
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1301t⟩
theorem c1301tll_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tll.values = true := by
  decide +kernel
theorem c1301tlr_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tlr.values = true := by
  decide +kernel
theorem c1301tl_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1301tll c1301tlr (by decide +kernel) c1301tll_closed c1301tlr_closed
theorem c1301trl_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301trl.values = true := by
  decide +kernel
theorem c1301trr_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301trr.values = true := by
  decide +kernel
theorem c1301tr_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1301trl c1301trr (by decide +kernel) c1301trl_closed c1301trr_closed
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1301tl c1301tr (by decide +kernel) c1301tl_closed c1301tr_closed
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 1060393277
noncomputable def c1302tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c33c0ff030300f000c0c303cc30f0
noncomputable def c1302tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f04c01c330ccc3f30f01
noncomputable def c1302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1302tll c1302tlr
noncomputable def c1302trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ecc0b0c2cf0b3cd03370cd0f37002
noncomputable def c1302trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33cff8333cccf0fe0cfb33e03f83fe
noncomputable def c1302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1302trl c1302trr
noncomputable def c1302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1302tl c1302tr
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1302t⟩
theorem c1302tll_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tll.values = true := by
  decide +kernel
theorem c1302tlr_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tlr.values = true := by
  decide +kernel
theorem c1302tl_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1302tll c1302tlr (by decide +kernel) c1302tll_closed c1302tlr_closed
theorem c1302trl_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302trl.values = true := by
  decide +kernel
theorem c1302trr_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302trr.values = true := by
  decide +kernel
theorem c1302tr_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1302trl c1302trr (by decide +kernel) c1302trl_closed c1302trr_closed
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1302tl c1302tr (by decide +kernel) c1302tl_closed c1302tr_closed
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 1060553277
noncomputable def c1303tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c33c0ff030300f000c0c303cc30f0
noncomputable def c1303tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0f073c13f040c1c330ccc3f330c1
noncomputable def c1303tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1303tll c1303tlr
noncomputable def c1303trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e3c0b0c2cf08c020f373cdc00b302
noncomputable def c1303trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33cff8333cccf0fe0cfb33e03f83fe
noncomputable def c1303tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1303trl c1303trr
noncomputable def c1303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1303tl c1303tr
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1303t⟩
theorem c1303tll_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tll.values = true := by
  decide +kernel
theorem c1303tlr_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tlr.values = true := by
  decide +kernel
theorem c1303tl_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1303tll c1303tlr (by decide +kernel) c1303tll_closed c1303tlr_closed
theorem c1303trl_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303trl.values = true := by
  decide +kernel
theorem c1303trr_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303trr.values = true := by
  decide +kernel
theorem c1303tr_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1303trl c1303trr (by decide +kernel) c1303trl_closed c1303trr_closed
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1303tl c1303tr (by decide +kernel) c1303tl_closed c1303tr_closed
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 1060713277
noncomputable def c1304tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c33c0ff030300f000c0c303cc30f0
noncomputable def c1304tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0f073c13f040c1c330ccc3f330c1
noncomputable def c1304tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1304tll c1304tlr
noncomputable def c1304trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ecf0803ec0fb3020f373cdc00b0c2
noncomputable def c1304trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333cccf3fe03fb0fe0ff8c33
noncomputable def c1304tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1304trl c1304trr
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1304t⟩
theorem c1304tll_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tll.values = true := by
  decide +kernel
theorem c1304tlr_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tlr.values = true := by
  decide +kernel
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1304tll c1304tlr (by decide +kernel) c1304tll_closed c1304tlr_closed
theorem c1304trl_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304trl.values = true := by
  decide +kernel
theorem c1304trr_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304trr.values = true := by
  decide +kernel
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1304trl c1304trr (by decide +kernel) c1304trl_closed c1304trr_closed
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 1061033277
noncomputable def c1305tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c33c0ff030300f000c0c303cc30f0
noncomputable def c1305tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c1c330ccc3f330c1
noncomputable def c1305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1305tll c1305tlr
noncomputable def c1305trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ec3cb3f200fb032c3343cdcf37332
noncomputable def c1305trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333cccc3feccf80fec3fb3fe
noncomputable def c1305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1305trl c1305trr
noncomputable def c1305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1305tl c1305tr
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1305t⟩
theorem c1305tll_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tll.values = true := by
  decide +kernel
theorem c1305tlr_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tlr.values = true := by
  decide +kernel
theorem c1305tl_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1305tll c1305tlr (by decide +kernel) c1305tll_closed c1305tlr_closed
theorem c1305trl_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305trl.values = true := by
  decide +kernel
theorem c1305trr_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305trr.values = true := by
  decide +kernel
theorem c1305tr_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1305trl c1305trr (by decide +kernel) c1305trl_closed c1305trr_closed
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1305tl c1305tr (by decide +kernel) c1305tl_closed c1305tr_closed
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 1061833277
noncomputable def c1306tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c33c0ff030300f000c0c303cc30f0
noncomputable def c1306tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c1c330ccc3f330c1
noncomputable def c1306tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1306tll c1306tlr
noncomputable def c1306trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ec3cb3f200fb032c3343cdcf37332
noncomputable def c1306trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333cccc3feccf80fec3fb3fe
noncomputable def c1306tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1306trl c1306trr
noncomputable def c1306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1306tl c1306tr
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1306t⟩
theorem c1306tll_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tll.values = true := by
  decide +kernel
theorem c1306tlr_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tlr.values = true := by
  decide +kernel
theorem c1306tl_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1306tll c1306tlr (by decide +kernel) c1306tll_closed c1306tlr_closed
theorem c1306trl_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306trl.values = true := by
  decide +kernel
theorem c1306trr_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306trr.values = true := by
  decide +kernel
theorem c1306tr_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1306trl c1306trr (by decide +kernel) c1306trl_closed c1306trr_closed
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1306tl c1306tr (by decide +kernel) c1306tl_closed c1306tr_closed
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 1061993277
noncomputable def c1307tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c33c0ff030300f000c0c303cc30f0
noncomputable def c1307tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc133043c1cf040c1c330ccc3f330c1
noncomputable def c1307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1307tll c1307tlr
noncomputable def c1307trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ec3cb3f200fb032c3343cdcf37332
noncomputable def c1307trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333cccc3feccf80fec3fb3fe
noncomputable def c1307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1307trl c1307trr
noncomputable def c1307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1307tl c1307tr
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1307t⟩
theorem c1307tll_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tll.values = true := by
  decide +kernel
theorem c1307tlr_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tlr.values = true := by
  decide +kernel
theorem c1307tl_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1307tll c1307tlr (by decide +kernel) c1307tll_closed c1307tlr_closed
theorem c1307trl_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307trl.values = true := by
  decide +kernel
theorem c1307trr_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307trr.values = true := by
  decide +kernel
theorem c1307tr_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1307trl c1307trr (by decide +kernel) c1307trl_closed c1307trr_closed
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1307tl c1307tr (by decide +kernel) c1307tl_closed c1307tr_closed
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 1062153277
noncomputable def c1308tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c33c0ff030300f000c0c303cc30f0
noncomputable def c1308tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0f073c13f040c1c330ccc3f330c1
noncomputable def c1308tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1308tll c1308tlr
noncomputable def c1308trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e33cb3f23fcb3320f373cdc0cb0f2
noncomputable def c1308trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33cff8333cccf0fe0cfb33e03f83fe
noncomputable def c1308tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1308trl c1308trr
noncomputable def c1308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1308tl c1308tr
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1308t⟩
theorem c1308tll_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tll.values = true := by
  decide +kernel
theorem c1308tlr_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tlr.values = true := by
  decide +kernel
theorem c1308tl_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1308tll c1308tlr (by decide +kernel) c1308tll_closed c1308tlr_closed
theorem c1308trl_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308trl.values = true := by
  decide +kernel
theorem c1308trr_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308trr.values = true := by
  decide +kernel
theorem c1308tr_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1308trl c1308trr (by decide +kernel) c1308trl_closed c1308trr_closed
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1308tl c1308tr (by decide +kernel) c1308tl_closed c1308tr_closed
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 1062313277
noncomputable def c1309tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330ff03030f0c03c30f000c0c303cc0cf0
noncomputable def c1309tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf04fcc33303cccf300c1
noncomputable def c1309tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c1309tll c1309tlr
noncomputable def c1309trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfb3f200fb03ec0cb332c3343cdcf370f2
noncomputable def c1309trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3ccccf3333cf3fe03fb0fe0ff8333
noncomputable def c1309tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1309trl c1309trr
noncomputable def c1309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1309tl c1309tr
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1309t⟩
theorem c1309tll_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tll.values = true := by
  decide +kernel
theorem c1309tlr_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tlr.values = true := by
  decide +kernel
theorem c1309tl_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c1309tll c1309tlr (by decide +kernel) c1309tll_closed c1309tlr_closed
theorem c1309trl_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309trl.values = true := by
  decide +kernel
theorem c1309trr_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309trr.values = true := by
  decide +kernel
theorem c1309tr_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1309trl c1309trr (by decide +kernel) c1309trl_closed c1309trr_closed
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1309tl c1309tr (by decide +kernel) c1309tl_closed c1309tr_closed
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 1059273297
noncomputable def c1310tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0400cd0cc303f0c0030433f00ffc030f0000c03030033c0300c
noncomputable def c1310tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f333fcc0f33303ccccf3033f8c03303f34003e003f80333
noncomputable def c1310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1310tl c1310tr
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1310t⟩
theorem c1310tl_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tl.values = true := by
  decide +kernel
theorem c1310tr_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tr.values = true := by
  decide +kernel
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1310tl c1310tr (by decide +kernel) c1310tl_closed c1310tr_closed
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 3619273437
noncomputable def c1311tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc0c3c33c3cf03fc3f3003c3c3000c0c303cc30f0
noncomputable def c1311tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c10f04ffcfff00c1c3f0cfc3cf3f3c03f3cfc
noncomputable def c1311tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1311tll c1311tlr
noncomputable def c1311trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf833ecf34fcdff34ccdf3340cd3f07fc1c3343cd
noncomputable def c1311trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3ff330c3f30f0ccf333c3f83fecff8f33
noncomputable def c1311tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1311trl c1311trr
noncomputable def c1311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1311tl c1311tr
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1311t⟩
theorem c1311tll_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tll.values = true := by
  decide +kernel
theorem c1311tlr_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tlr.values = true := by
  decide +kernel
theorem c1311tl_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1311tll c1311tlr (by decide +kernel) c1311tll_closed c1311tlr_closed
theorem c1311trl_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311trl.values = true := by
  decide +kernel
theorem c1311trr_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311trr.values = true := by
  decide +kernel
theorem c1311tr_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1311trl c1311trr (by decide +kernel) c1311trl_closed c1311trr_closed
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1311tl c1311tr (by decide +kernel) c1311tl_closed c1311tr_closed
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 16419273437
noncomputable def c1312tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3cf0f0ff033c3cf0ffc3f3003c3c3000c0c303cc30f0
noncomputable def c1312tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3043c103070c13307cfc3ff30fcfcf00fc33f3ffc
noncomputable def c1312tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1312tll c1312tlr
noncomputable def c1312trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e0cfbfcdcf34fcd00f8ccdf3340cd3f07fc1c3343cd
noncomputable def c1312trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ffccc33fccfc333cccc3fe03fb0fecff8f33
noncomputable def c1312tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1312trl c1312trr
noncomputable def c1312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1312tl c1312tr
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1312t⟩
theorem c1312tll_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tll.values = true := by
  decide +kernel
theorem c1312tlr_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tlr.values = true := by
  decide +kernel
theorem c1312tl_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1312tll c1312tlr (by decide +kernel) c1312tll_closed c1312tlr_closed
theorem c1312trl_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312trl.values = true := by
  decide +kernel
theorem c1312trr_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312trr.values = true := by
  decide +kernel
theorem c1312tr_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1312trl c1312trr (by decide +kernel) c1312trl_closed c1312trr_closed
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1312tl c1312tr (by decide +kernel) c1312tl_closed c1312tr_closed
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 6179273457
noncomputable def c1313tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x10f1ccaad2ae38072ac4010f99472a2ae3e651ca8010e01caad0000664d180010e39472a2ae3800018000000000600043800018000003934602ae38e51ca8
noncomputable def c1313tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x21d201cacd5c748072b353d5c000e4740024a3991d3d5d28e647400000032010001268c804043e64d4d4010e3935352ae38e4d4d4ab8f9935350002000391d
noncomputable def c1313tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2947361745604) c1313tll c1313tlr
noncomputable def c1313trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3d5d9944f98000007269300083934e38002664d38e3d5c3944f99c7aca3974900080000e39c7a800374971d31ccacd487a800374921eb28e5d24f57000038e
noncomputable def c1313trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x21d51cca36dc7547328db71eb1cc9aec87500728db71d401ca36c87a80726bb71ea01c9aec043e656527010e395949eae38e56527ab8f995949c87ac7326bb
noncomputable def c1313tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74655379) c1313trl c1313trr
noncomputable def c1313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 581103201077) c1313tl c1313tr
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4a398e6401cb3288e51cc9a39340018000), (unpackWindows 7 3 5 0xe3d487a9eaeab8e021c0020000), c1313t⟩
theorem c1313tll_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313tll.values = true := by
  decide +kernel
theorem c1313tlr_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313tlr.values = true := by
  decide +kernel
theorem c1313tl_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2947361745604) c1313tll c1313tlr (by decide +kernel) c1313tll_closed c1313tlr_closed
theorem c1313trl_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313trl.values = true := by
  decide +kernel
theorem c1313trr_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313trr.values = true := by
  decide +kernel
theorem c1313tr_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74655379) c1313trl c1313trr (by decide +kernel) c1313trl_closed c1313trr_closed
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 581103201077) c1313tl c1313tr (by decide +kernel) c1313tl_closed c1313tr_closed
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 11299273457
noncomputable def c1314tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x43e372bb4012a39636a004abe58da8010e01caed00000e4d180000000006000438000180bc0e00006000006e4d180
noncomputable def c1314tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3de0393e474002000391d3de0000e4740000003201010ef935372f0380727e0bc0f27c9f8000049a3201
noncomputable def c1314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18134389980) c1314tll c1314tlr
noncomputable def c1314trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26e4d38e00080000e38f78000038e00083934e3887bcb1b84921d201cb0d4874c9f2c3521ee000e1240024b1b955
noncomputable def c1314trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x21ef27c9b0c043be5852721ee01c9b0c00063726933de03960fb8f783e583ee000001c9a4c0438e58527
noncomputable def c1314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 615557790) c1314trl c1314trr
noncomputable def c1314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1063069743389) c1314tl c1314tr
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9636f96072c637293e401c9f278e4fdc9a39340018000), (unpackWindows 5 3 5 0x10f73de0021c0020000), c1314t⟩
theorem c1314tll_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tll.values = true := by
  decide +kernel
theorem c1314tlr_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tlr.values = true := by
  decide +kernel
theorem c1314tl_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18134389980) c1314tll c1314tlr (by decide +kernel) c1314tll_closed c1314tlr_closed
theorem c1314trl_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314trl.values = true := by
  decide +kernel
theorem c1314trr_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314trr.values = true := by
  decide +kernel
theorem c1314tr_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 615557790) c1314trl c1314trr (by decide +kernel) c1314trl_closed c1314trr_closed
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1063069743389) c1314tl c1314tr (by decide +kernel) c1314tl_closed c1314tr_closed
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 15139273457
noncomputable def c1315tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcc931e3d670f248e8f59ccc923a3d670f24c78f59ccc9200006000000e8f1800000000060004480001803c920000600000478f180
noncomputable def c1315tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x249680748e801123a3d790044c78f5e4225a01d23a0f24c63c3c4011318f32f0f2480743c4cc9201d0f13324c63c3c4
noncomputable def c1315tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18388307132) c1315tlll c1315tllr
noncomputable def c1315tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1c78c80732bc7918f00000000c80400051e3201ccae3a463c004bc7918f0925b18f23a004b8e918f03cae3a463c0f2bc7918f0
noncomputable def c1315tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8958074d3d01131e478d4f24c791e35cc931e478d4f248e91e3549e4000e8953990003a2501123a478d73248e91e35
noncomputable def c1315tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536885797) c1315tlrl c1315tlrr
noncomputable def c1315tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590228998376) c1315tll c1315tlr
noncomputable def c1315trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4e65c8c79753995231e5d0009c8c79752797231e5d2272000e5440025231e5d225718f34f6495c63cd3d924e000e5452795231e5d
noncomputable def c1315trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x12790e914c64e6400012380020e8f48e00091e3d238002000048e227348c65c6493f2319712273c8c65c5279000048e
noncomputable def c1315trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2513581578609) c1315trll c1315trlr
noncomputable def c1315trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4e65c8f2e9d399523cba70009c8f2e9d279723cba7000118f1e4c002523cba749e51e4531939947914c6000001d1e4d279523cba7
noncomputable def c1315trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x89cc63c7cb924e01d1f2c89c80747cb924f18f1f2cf24c79a6af3c923a69abf3248e9a6af01131e69abf324c79a6af
noncomputable def c1315trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18403141295) c1315trrl c1315trrr
noncomputable def c1315tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1346755957958) c1315trl c1315trr
noncomputable def c1315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2514032741693) c1315tl c1315tr
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x231e00748f223a47918d2318f1e3a3c0018000), (unpackWindows 9 3 5 0x11394e6493cb3249e490113249c0020000), c1315t⟩
theorem c1315tlll_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tlll.values = true := by
  decide +kernel
theorem c1315tllr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tllr.values = true := by
  decide +kernel
theorem c1315tll_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18388307132) c1315tlll c1315tllr (by decide +kernel) c1315tlll_closed c1315tllr_closed
theorem c1315tlrl_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tlrl.values = true := by
  decide +kernel
theorem c1315tlrr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tlrr.values = true := by
  decide +kernel
theorem c1315tlr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536885797) c1315tlrl c1315tlrr (by decide +kernel) c1315tlrl_closed c1315tlrr_closed
theorem c1315tl_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590228998376) c1315tll c1315tlr (by decide +kernel) c1315tll_closed c1315tlr_closed
theorem c1315trll_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315trll.values = true := by
  decide +kernel
theorem c1315trlr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315trlr.values = true := by
  decide +kernel
theorem c1315trl_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2513581578609) c1315trll c1315trlr (by decide +kernel) c1315trll_closed c1315trlr_closed
theorem c1315trrl_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315trrl.values = true := by
  decide +kernel
theorem c1315trrr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315trrr.values = true := by
  decide +kernel
theorem c1315trr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18403141295) c1315trrl c1315trrr (by decide +kernel) c1315trrl_closed c1315trrr_closed
theorem c1315tr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1346755957958) c1315trl c1315trr (by decide +kernel) c1315trl_closed c1315trr_closed
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2514032741693) c1315tl c1315tr (by decide +kernel) c1315tl_closed c1315tr_closed
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 18979273457
noncomputable def c1316tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2000391d3d5c000e4740438e4d4d40000000c80400049a3201000039346000438e51cac000000006000438000180ab8e00006000438072ab4
noncomputable def c1316tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x10e395979c0438e565a721ea01c9aec87580728db3d5c0000e380020e4d38e21f201cad1487a800374900080000e380000072693
noncomputable def c1316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 581029014325) c1316tl c1316tr
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe439340018000), (unpackWindows 5 3 5 0x10f53d5c021c0020000), c1316t⟩
theorem c1316tl_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316tl.values = true := by
  decide +kernel
theorem c1316tr_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316tr.values = true := by
  decide +kernel
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 581029014325) c1316tl c1316tr (by decide +kernel) c1316tl_closed c1316tr_closed
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 22819273457
noncomputable def c1317tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x10e39353500438072ab4010f65caad00000e4d180000000006000438000180ac0e00006000002e4d180
noncomputable def c1317tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x21d201cacd4f58000391d00092b2e47400049a3201ac3201c9f62b0cc9f27d80000000c804002000391d
noncomputable def c1317tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18184721620) c1317tll c1317tlr
noncomputable def c1317tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x21eb27c9b0c043be565a721ea01c9b0c00059726933d60f95b2b80000072693010e395969c0022e4d38e3d600000e380020e4d38e3d60f93e59487a800384921eb2b2e124f580e4f96500080000e38f580e56cae
noncomputable def c1317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 581106084661) c1317tl c1317tr
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x7cac395a4f9597200e4f93c727ae4d1c9b2b2c0018000), (unpackWindows 5 3 5 0x10f53d60021c0020000), c1317t⟩
theorem c1317tll_closed : every (GhostNGram.checkLocal c1317M c1317S 2) c1317tll.values = true := by
  decide +kernel
theorem c1317tlr_closed : every (GhostNGram.checkLocal c1317M c1317S 2) c1317tlr.values = true := by
  decide +kernel
theorem c1317tl_closed : every (GhostNGram.checkLocal c1317M c1317S 2) c1317tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18184721620) c1317tll c1317tlr (by decide +kernel) c1317tll_closed c1317tlr_closed
theorem c1317tr_closed : every (GhostNGram.checkLocal c1317M c1317S 2) c1317tr.values = true := by
  decide +kernel
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 2) c1317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 581106084661) c1317tl c1317tr (by decide +kernel) c1317tl_closed c1317tr_closed
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 25379273457
noncomputable def c1318tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x8748070b350008000e074f57000381d0001068c8040438e0d4d40000000c8040004da3201010f65cead00002e6d180010e01c2ad2ae3800018000000000600043800018000003834600043e173ab4
noncomputable def c1318tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x43e1785d721ea01c1aec043d9785d70008bc2e67c000617369300090b2e67c0438e165a7000001c1a4c0020e0d38e0008b9b4e38002000038e21eb0b2f13487aaf0bc4d3d5c0000e380005973693
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 582639171393) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xc2f165e070b6173b2e601c17368e0d5e170b2c0018000), (unpackWindows 5 3 5 0x10f53d5c021c0020000), c1318t⟩
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tl.values = true := by
  decide +kernel
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318tr.values = true := by
  decide +kernel
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 2) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 582639171393) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 1060233477
noncomputable def c1319t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333003f80cfe3f308f0023c308003e00f04333c003040cf0000c030300c0f000cd
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c1319t⟩
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319t.values = true := by
  decide +kernel
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 1123273217
noncomputable def c1320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e0ccc0cd0f3403e33c0ff000c0c303cc00c1
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1320t⟩
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320t.values = true := by
  decide +kernel
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 1187433237
noncomputable def c1321tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc0ff0c3c0cf00fc33303cc0c3000c30300cc00f0
noncomputable def c1321tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cc3f330cc33303cccc30f0cc030c0c0c300cc
noncomputable def c1321tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c1321tll c1321tlr
noncomputable def c1321trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c30b0cd0f373cdcf04fc1c304cc10f040cd
noncomputable def c1321trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccc3fecff8333ccf80fe00fb03e0cfb0fe
noncomputable def c1321tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1321trl c1321trr
noncomputable def c1321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1321tl c1321tr
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1321t⟩
theorem c1321tll_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tll.values = true := by
  decide +kernel
theorem c1321tlr_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tlr.values = true := by
  decide +kernel
theorem c1321tl_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c1321tll c1321tlr (by decide +kernel) c1321tll_closed c1321tlr_closed
theorem c1321trl_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321trl.values = true := by
  decide +kernel
theorem c1321trr_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321trr.values = true := by
  decide +kernel
theorem c1321tr_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1321trl c1321trr (by decide +kernel) c1321trl_closed c1321trr_closed
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1321tl c1321tr (by decide +kernel) c1321tl_closed c1321tr_closed
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 1187433257
noncomputable def c1322tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303030c3fc000cc0300f033c033000c0c303cc03f0
noncomputable def c1322tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3043c10c073010304fcc0004ccc3c300cc0f33001
noncomputable def c1322tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c1322tll c1322tlr
noncomputable def c1322trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30b0c2cf340020c080cdc33430d003700dcc343cd
noncomputable def c1322trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccccf33c0ccc330ccf0fe0ff833e0f0803e03f8033
noncomputable def c1322tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1322trl c1322trr
noncomputable def c1322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1322tl c1322tr
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1322t⟩
theorem c1322tll_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tll.values = true := by
  decide +kernel
theorem c1322tlr_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tlr.values = true := by
  decide +kernel
theorem c1322tl_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c1322tll c1322tlr (by decide +kernel) c1322tll_closed c1322tlr_closed
theorem c1322trl_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322trl.values = true := by
  decide +kernel
theorem c1322trr_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322trr.values = true := by
  decide +kernel
theorem c1322tr_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1322trl c1322trr (by decide +kernel) c1322trl_closed c1322trr_closed
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1322tl c1322tr (by decide +kernel) c1322tl_closed c1322tr_closed
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 1187433277
noncomputable def c1323tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c30303f03fc000c3cc00f000c0c300cc0cf0
noncomputable def c1323tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c103340c1c3043c133303cccc30f0c0330fcc
noncomputable def c1323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c1323tll c1323tlr
noncomputable def c1323trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2cf080c2c308cc2c0083020f373cd000b302
noncomputable def c1323trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf3fe0ccf33303fb0fec0f833eccf83fe
noncomputable def c1323tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1323trl c1323trr
noncomputable def c1323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1323tl c1323tr
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1323t⟩
theorem c1323tll_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tll.values = true := by
  decide +kernel
theorem c1323tlr_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tlr.values = true := by
  decide +kernel
theorem c1323tl_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c1323tll c1323tlr (by decide +kernel) c1323tll_closed c1323tlr_closed
theorem c1323trl_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323trl.values = true := by
  decide +kernel
theorem c1323trr_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323trr.values = true := by
  decide +kernel
theorem c1323tr_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1323trl c1323trr (by decide +kernel) c1323trl_closed c1323trr_closed
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1323tl c1323tr (by decide +kernel) c1323tl_closed c1323tr_closed
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 1187433437
noncomputable def c1324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf833303080cd0f3403e0cf0ff000f0f3000c0c3033c00c1
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1324t⟩
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324t.values = true := by
  decide +kernel
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 1187433457
noncomputable def c1325tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcd30334f0c10030430c1fc304333c3ccf33030000c0303000cf3f33c
noncomputable def c1325tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccff333ff3f803330cccc0cfe0f3f8c03e03308003ef00f8fcfe
noncomputable def c1325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c1325tl c1325tr
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c1325t⟩
theorem c1325tl_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tl.values = true := by
  decide +kernel
theorem c1325tr_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tr.values = true := by
  decide +kernel
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c1325tl c1325tr (by decide +kernel) c1325tl_closed c1325tr_closed
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 1187433477
noncomputable def c1326tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333cf00f0033c0ccf33030000c0c0300c0c0c03c
noncomputable def c1326tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc008c0cdf033730c1fccf000c10c30400cd
noncomputable def c1326tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c1326tll c1326tlr
noncomputable def c1326trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33f80cfe333f8003e3c30bf0c203308c03e
noncomputable def c1326trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcccf33333cccc0333cf3f8fcfeff3f83333
noncomputable def c1326tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15614) c1326trl c1326trr
noncomputable def c1326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c1326tl c1326tr
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1326t⟩
theorem c1326tll_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tll.values = true := by
  decide +kernel
theorem c1326tlr_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tlr.values = true := by
  decide +kernel
theorem c1326tl_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c1326tll c1326tlr (by decide +kernel) c1326tll_closed c1326tlr_closed
theorem c1326trl_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326trl.values = true := by
  decide +kernel
theorem c1326trr_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326trr.values = true := by
  decide +kernel
theorem c1326tr_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15614) c1326trl c1326trr (by decide +kernel) c1326trl_closed c1326trr_closed
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c1326tl c1326tr (by decide +kernel) c1326tl_closed c1326tr_closed
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 1187753217
noncomputable def c1327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf83330f340c200f8ff00304f3000c0c3033c00cd
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1327t⟩
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327t.values = true := by
  decide +kernel
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 3747913217
noncomputable def c1328t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c003e00ccc00cd000c03030003040cc2
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1328t⟩
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328t.values = true := by
  decide +kernel
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 5027913217
noncomputable def c1329t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c030f000f8003300ccc00020030800c1000c03030003340cc2
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1329t⟩
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329t.values = true := by
  decide +kernel
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 8867913217
noncomputable def c1330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f0cf80c200f83330334ff00304f3000c0c3033c03cd
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1330t⟩
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330t.values = true := by
  decide +kernel
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 15267913217
noncomputable def c1331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0cf80c200f83330334ff00304f3000c0c3033c03cd
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1331t⟩
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  decide +kernel
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 17827913217
noncomputable def c1332t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03f00cfcc03303308003e00ccf30020c30800c1000c030300033730c2
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1332t⟩
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 2) c1332t.values = true := by
  decide +kernel
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 22947913217
noncomputable def c1333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0cf80c200f83330334ff00304f3000c0c3033c03cd
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1333t⟩
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333t.values = true := by
  decide +kernel
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 1188233217
noncomputable def c1334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e0ccc0c203343cd00f8cf03fc033000c0c303cc00c1
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1334t⟩
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  decide +kernel
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 1189033237
noncomputable def c1335tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3300ccfc0cf00fc0ff003c33303cc0c3000c30300cc30f0
noncomputable def c1335tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc1c3073cc33303cc3f33f0c033330cf03030c3c330cc
noncomputable def c1335tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c1335tll c1335tlr
noncomputable def c1335trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c80f20f373cdc3cbfc103373c1f3043c13f070cd
noncomputable def c1335trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf33fccc3330ffb3fecccf0fe33fb33ec0f833e03fbcfe
noncomputable def c1335tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1335trl c1335trr
noncomputable def c1335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1335tl c1335tr
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1335t⟩
theorem c1335tll_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tll.values = true := by
  decide +kernel
theorem c1335tlr_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tlr.values = true := by
  decide +kernel
theorem c1335tl_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c1335tll c1335tlr (by decide +kernel) c1335tll_closed c1335tlr_closed
theorem c1335trl_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335trl.values = true := by
  decide +kernel
theorem c1335trr_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335trr.values = true := by
  decide +kernel
theorem c1335tr_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1335trl c1335trr (by decide +kernel) c1335trl_closed c1335trr_closed
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1335tl c1335tr (by decide +kernel) c1335tl_closed c1335tr_closed
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 1189033257
noncomputable def c1336tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c1336tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3730d03370cdc3073c1c007301030700d
noncomputable def c1336tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1336tll c1336tlr
noncomputable def c1336trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f83f200f833ec3c8cf200c833203cbcf2
noncomputable def c1336trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cccc3333fbcfe0ffbc33
noncomputable def c1336tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1336trl c1336trr
noncomputable def c1336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1336tl c1336tr
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1336t⟩
theorem c1336tll_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tll.values = true := by
  decide +kernel
theorem c1336tlr_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tlr.values = true := by
  decide +kernel
theorem c1336tl_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1336tll c1336tlr (by decide +kernel) c1336tll_closed c1336tlr_closed
theorem c1336trl_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336trl.values = true := by
  decide +kernel
theorem c1336trr_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336trr.values = true := by
  decide +kernel
theorem c1336tr_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1336trl c1336trr (by decide +kernel) c1336trl_closed c1336trr_closed
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1336tl c1336tr (by decide +kernel) c1336tl_closed c1336tr_closed
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 1189033277
noncomputable def c1337tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c3033c0c3c30cf000c0c303cc0ff0
noncomputable def c1337tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c83cdcf340cd3f300c1c3070cd
noncomputable def c1337tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1337tll c1337tlr
noncomputable def c1337trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333e00fb03e0cfbcf203cb0f233cb3f2
noncomputable def c1337trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccf3fec3f8cfef3f8333
noncomputable def c1337tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1337trl c1337trr
noncomputable def c1337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1337tl c1337tr
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1337t⟩
theorem c1337tll_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tll.values = true := by
  decide +kernel
theorem c1337tlr_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tlr.values = true := by
  decide +kernel
theorem c1337tl_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1337tll c1337tlr (by decide +kernel) c1337tll_closed c1337tlr_closed
theorem c1337trl_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337trl.values = true := by
  decide +kernel
theorem c1337trr_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337trr.values = true := by
  decide +kernel
theorem c1337tr_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1337trl c1337trr (by decide +kernel) c1337trl_closed c1337trr_closed
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1337tl c1337tr (by decide +kernel) c1337tl_closed c1337tr_closed
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 1189033457
noncomputable def c1338tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33400c13c307f0c10ccf0f33c000c03030cc0c3f33c
noncomputable def c1338tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f333ff3f803333cccc3cfe033c8003ef00f8fcfe
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c1338t⟩
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tl.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tr.values = true := by
  decide +kernel
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 2469193217
noncomputable def c1339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c33e0ccc0f203343cd00f8c0d3fc00c13cc003030c033033c0f0d
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1339t⟩
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339t.values = true := by
  decide +kernel
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part117
