import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1958M : Machine 4 := unpackMachine4 14089021497
noncomputable def c1958tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xada80038e0036a01c63800dac6388a8036b88e22a00028f136dc0001854da500004713694000000006010da80001800150001da500da8e388a8
noncomputable def c1958tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15001e14d4000614e28100011c29c540028f0aba101500000a040000003281036b18c63800dae2318e0036b1c46380000470a281
noncomputable def c1958tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58668030176) c1958tll c1958tlr
noncomputable def c1958trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa0001038006e231c55001b1c47154a828000382015a01c71540068e31c55000118e14d400062385352a1a000f154006c631c55
noncomputable def c1958trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1b88e2b3c0568078acf001a38e2b3c006c638acf000b1c2a6e8a868000a9f000a38e26a8002c6389aa000b88e26a8006c70aacf
noncomputable def c1958tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24562338218) c1958trl c1958trr
noncomputable def c1958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 685999413) c1958tl c1958tr
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xc47118e071c00788e2388c63188e3100e31c280018000), (unpackWindows 6 3 5 0xa8680ad001a02a00028000), c1958t⟩
theorem c1958tll_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tll.values = true := by
  decide +kernel
theorem c1958tlr_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tlr.values = true := by
  decide +kernel
theorem c1958tl_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58668030176) c1958tll c1958tlr (by decide +kernel) c1958tll_closed c1958tlr_closed
theorem c1958trl_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958trl.values = true := by
  decide +kernel
theorem c1958trr_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958trr.values = true := by
  decide +kernel
theorem c1958tr_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24562338218) c1958trl c1958trr (by decide +kernel) c1958trl_closed c1958trr_closed
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 685999413) c1958tl c1958tr (by decide +kernel) c1958tl_closed c1958tr_closed
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 14089029497
noncomputable def c1959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330e30fcc0e3334c320c3b03103c40fc00c3c30c3f30f1
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1959t⟩
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959t.values = true := by
  decide +kernel
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 14089101497
noncomputable def c1960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc703dcfc7cf10fc4ff1c3c703103c40fc00c3c30c3f0cf1
noncomputable def c1960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff38c3ff33bc0e3338fce30c8ffdfff43fd33f7cfdcff4c0e
noncomputable def c1960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1960tl c1960tr
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1960t⟩
theorem c1960tl_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tl.values = true := by
  decide +kernel
theorem c1960tr_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tr.values = true := by
  decide +kernel
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1960tl c1960tr (by decide +kernel) c1960tl_closed c1960tr_closed
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 14089109497
noncomputable def c1961tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x192630d7863745592435e18dd000110d7863748e3740003557098dd0000d55c4637400035570045d85f4d56c0001435e17ca0014a0001d1140000136e14450a45d000003000000000000c01d54d0000030000001f4c70c01925d0000d55c
noncomputable def c1961tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x14a44000395d4528e0000d79545d54000394d4014a85f4db1d25d54000394d637550000e5350000131c31404014a00000501000000003140638e30d7863742638c35e18dd118e30d7863747556435e125f000005e17d315
noncomputable def c1961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 4823474266996) c1961tll c1961tlr
noncomputable def c1961trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1925d00394e568e37400d784e8014a00394e462637400d784e9925d0035e13a0117400d784e918dd0035e13a00015f4db84a8000500000a0e00015f4c7283852850000070245d3800035e56374e0000d7950000217d31c08014a0035e13a
noncomputable def c1961trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x8e38c00d7761c00117d36dd872638c00d7761d92630035dd870118c00d7761d18e30035dd8745d55785f653e375500000d0f14a440000747e38dd00394e562637400e5395918dd00394e5625d540000343d56490035dd87
noncomputable def c1961tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 4797482225238) c1961trl c1961trr
noncomputable def c1961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 166361263298453) c1961tl c1961tr
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0xd785785f7d36c00d785f4df4c70000c0000), (unpackWindows 20 3 6 0x8e38d18e32638c04636498e38dd4637498dd01175925d75566375545d54975514a440011005295649000140000), c1961t⟩
theorem c1961tll_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tll.values = true := by
  decide +kernel
theorem c1961tlr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tlr.values = true := by
  decide +kernel
theorem c1961tl_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 4823474266996) c1961tll c1961tlr (by decide +kernel) c1961tll_closed c1961tlr_closed
theorem c1961trl_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961trl.values = true := by
  decide +kernel
theorem c1961trr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961trr.values = true := by
  decide +kernel
theorem c1961tr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 4797482225238) c1961trl c1961trr (by decide +kernel) c1961trl_closed c1961trr_closed
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 166361263298453) c1961tl c1961tr (by decide +kernel) c1961tl_closed c1961tr_closed
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 14089117497
noncomputable def c1962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1f3f303103c70fc00c3c3003f0cfc
noncomputable def c1962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcc3ff3f4c32303bc3f
noncomputable def c1962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1962tl c1962tr
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1962t⟩
theorem c1962tl_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tl.values = true := by
  decide +kernel
theorem c1962tr_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tr.values = true := by
  decide +kernel
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1962tl c1962tr (by decide +kernel) c1962tl_closed c1962tr_closed
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 21769013497
noncomputable def c1963tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1300c400f1303c73330000c003300ccc0c0fc
noncomputable def c1963tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303fcc038330eccc3b3032303340ccd33334300e
noncomputable def c1963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c1963tl c1963tr
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1963t⟩
theorem c1963tl_closed : every (GhostNGram.checkLocal c1963M c1963S 2) c1963tl.values = true := by
  decide +kernel
theorem c1963tr_closed : every (GhostNGram.checkLocal c1963M c1963S 2) c1963tr.values = true := by
  decide +kernel
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 2) c1963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c1963tl c1963tr (by decide +kernel) c1963tl_closed c1963tr_closed
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 23049013497
noncomputable def c1964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc0cec338c0e0034c32f038cf103c70f1c3f0030c0c00fcc0c7cf1
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1964t⟩
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964t.values = true := by
  decide +kernel
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 24392965497
noncomputable def c1965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3f0c3c3cf0cc3f30c80f1c3c70fc00c00fcc0c4c0e
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1965t⟩
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965t.values = true := by
  decide +kernel
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 24712965497
noncomputable def c1966t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303fc300e0cf0f303f300c400f1000c00f3c303f33032
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1966t⟩
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 2) c1966t.values = true := by
  decide +kernel
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 25032965497
noncomputable def c1967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e0fcf0f1c0c40f130cbcfc3ff30fc00c00fc33f3ffc
noncomputable def c1967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3fcc3f3fcfff3f0fccff
noncomputable def c1967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c1967tl c1967tr
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1967t⟩
theorem c1967tl_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967tl.values = true := by
  decide +kernel
theorem c1967tr_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967tr.values = true := by
  decide +kernel
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c1967tl c1967tr (by decide +kernel) c1967tl_closed c1967tr_closed
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 1288997537
noncomputable def c1968tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc70ff1300c400f1c03c733f0003f303f0000c003f00cfc0c0fc
noncomputable def c1968tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cfc0f3c33ceccf3b000f33f373032303340fcdc3f34300e
noncomputable def c1968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c1968tl c1968tr
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1968t⟩
theorem c1968tl_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968tl.values = true := by
  decide +kernel
theorem c1968tr_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968tr.values = true := by
  decide +kernel
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c1968tl c1968tr (by decide +kernel) c1968tl_closed c1968tr_closed
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 2568997537
noncomputable def c1969tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03f0c0fc3cfc3f3f0003f3c3f00cfc303f0000c003f030fc333f0
noncomputable def c1969tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc7fff1f3fc43ff1cffc40ff1c3fc400f1000c4c031c03c4cff1
noncomputable def c1969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246012) c1969tll c1969tlr
noncomputable def c1969trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff3430320ff373fcd3ff370fcd33f37c0cdc0334c0cd03f37cfcd
noncomputable def c1969trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cff0f3f000f00f3f03cf3cf3bf3ce0c03833ceccf38000f
noncomputable def c1969tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1969trl c1969trr
noncomputable def c1969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1969tl c1969tr
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1969t⟩
theorem c1969tll_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tll.values = true := by
  decide +kernel
theorem c1969tlr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tlr.values = true := by
  decide +kernel
theorem c1969tl_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246012) c1969tll c1969tlr (by decide +kernel) c1969tll_closed c1969tlr_closed
theorem c1969trl_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trl.values = true := by
  decide +kernel
theorem c1969trr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trr.values = true := by
  decide +kernel
theorem c1969tr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1969trl c1969trr (by decide +kernel) c1969trl_closed c1969trr_closed
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1969tl c1969tr (by decide +kernel) c1969tl_closed c1969tr_closed
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 8968997537
noncomputable def c1970tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30f340ff130334cf3130cc40f31003c4cffc30ff00ffc0ffc000300cfc00ff0303f0c031
noncomputable def c1970tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3f3f03cf03f3f00cf0ff3b000f00f3c300e0ffcb3ff20cfc8cfcdcc0cb30f2ccfc833ce
noncomputable def c1970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1970tl c1970tr
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1970t⟩
theorem c1970tl_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970tl.values = true := by
  decide +kernel
theorem c1970tr_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970tr.values = true := by
  decide +kernel
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1970tl c1970tr (by decide +kernel) c1970tl_closed c1970tr_closed
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 14088997537
noncomputable def c1971tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc033f0ccfc0f3f0c0fc0c3f0000c0303000fc3c3f0
noncomputable def c1971tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc3ffc3fff00c0f03ff0c3fc0cff0f3fc33ff0
noncomputable def c1971tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4080) c1971tlll c1971tllr
noncomputable def c1971tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccff0c3fcf0ff033fccc3f003fc303f3c0fc0c3f303fc
noncomputable def c1971tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff1300c400f1c03c43ffcc3ff0cffcf3ff33ffc
noncomputable def c1971tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c1971tlrl c1971tlrr
noncomputable def c1971tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196860) c1971tll c1971tlr
noncomputable def c1971trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033400cdc0334c0cdcffc4fff133fc7cff10ffc7fff1
noncomputable def c1971trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcd0ff373fcd3ff34cfcdf0f340fcdc3f37cfcd
noncomputable def c1971trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1971trll c1971trlr
noncomputable def c1971trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3fce3ff3bffce3cf3bf3ce0c03833ceccf383fce
noncomputable def c1971trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfff03fff0fff33ffcc3ffc03fc03ffc0fffc3ff
noncomputable def c1971trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196671) c1971trrl c1971trrr
noncomputable def c1971tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1971trl c1971trr
noncomputable def c1971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200689) c1971tl c1971tr
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1971t⟩
theorem c1971tlll_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tlll.values = true := by
  decide +kernel
theorem c1971tllr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tllr.values = true := by
  decide +kernel
theorem c1971tll_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4080) c1971tlll c1971tllr (by decide +kernel) c1971tlll_closed c1971tllr_closed
theorem c1971tlrl_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tlrl.values = true := by
  decide +kernel
theorem c1971tlrr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tlrr.values = true := by
  decide +kernel
theorem c1971tlr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c1971tlrl c1971tlrr (by decide +kernel) c1971tlrl_closed c1971tlrr_closed
theorem c1971tl_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196860) c1971tll c1971tlr (by decide +kernel) c1971tll_closed c1971tlr_closed
theorem c1971trll_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971trll.values = true := by
  decide +kernel
theorem c1971trlr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971trlr.values = true := by
  decide +kernel
theorem c1971trl_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1971trll c1971trlr (by decide +kernel) c1971trll_closed c1971trlr_closed
theorem c1971trrl_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971trrl.values = true := by
  decide +kernel
theorem c1971trrr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971trrr.values = true := by
  decide +kernel
theorem c1971trr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196671) c1971trrl c1971trrr (by decide +kernel) c1971trrl_closed c1971trrr_closed
theorem c1971tr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1971trl c1971trr (by decide +kernel) c1971trl_closed c1971trr_closed
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200689) c1971tl c1971tr (by decide +kernel) c1971tl_closed c1971tr_closed
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 21768997537
noncomputable def c1972tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30334c0f103fc4cff1303f0c031000c033f0ccfc000f1
noncomputable def c1972tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303ffccf3b003f00fff300e33f3730320c03833ce
noncomputable def c1972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1972tl c1972tr
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1972t⟩
theorem c1972tl_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tl.values = true := by
  decide +kernel
theorem c1972tr_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tr.values = true := by
  decide +kernel
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1972tl c1972tr (by decide +kernel) c1972tl_closed c1972tr_closed
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 23048997537
noncomputable def c1973tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfcdcc0c8c3cd03fc4c0cd03f34c0fc300c40ff0000c033f00ffc000f1
noncomputable def c1973tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff0fffc03fc03ffc0ffc33ce0ff38cff230fc80ff20c03b003f
noncomputable def c1973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1973tl c1973tr
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1973t⟩
theorem c1973tl_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tl.values = true := by
  decide +kernel
theorem c1973tr_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tr.values = true := by
  decide +kernel
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1973tl c1973tr (by decide +kernel) c1973tl_closed c1973tr_closed
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 137037537
noncomputable def c1974tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f34c3cd03f34c00d03fc4cff13033403f1003c4c0f1303f000300cfc333f0300c4c3f1
noncomputable def c1974tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0303c0c3f030cc0c3003cc00f33030ff3833ceccf3830ce0c03b300ecc33b3fce
noncomputable def c1974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1974tl c1974tr
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1974t⟩
theorem c1974tl_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974tl.values = true := by
  decide +kernel
theorem c1974tr_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974tr.values = true := by
  decide +kernel
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1974tl c1974tr (by decide +kernel) c1974tl_closed c1974tr_closed
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 201037537
noncomputable def c1975tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f34cfcd03fc4c0cd30f34c0fc300c40ff0000c033f00ffc000f1
noncomputable def c1975tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf030fc0c33ce0ff38330303fc8cff2303c803f230fc8300e
noncomputable def c1975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1975tl c1975tr
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1975t⟩
theorem c1975tl_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975tl.values = true := by
  decide +kernel
theorem c1975tr_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975tr.values = true := by
  decide +kernel
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1975tl c1975tr (by decide +kernel) c1975tl_closed c1975tr_closed
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 393037537
noncomputable def c1976tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc4cffc300c4cc310ffc0c0fc000c00c300cfc0ccfc
noncomputable def c1976tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03cffc8300e0f03b3f3203f373032cf0cb33f2
noncomputable def c1976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1976tl c1976tr
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1976t⟩
theorem c1976tl_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tl.values = true := by
  decide +kernel
theorem c1976tr_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tr.values = true := by
  decide +kernel
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1976tl c1976tr (by decide +kernel) c1976tl_closed c1976tr_closed
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 457037537
noncomputable def c1977tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffc000c40cfc333f0c3fc0ffc000fc000c003f00cfc0c0fc
noncomputable def c1977tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f340c0d30334cccd33cc400f1030c4cc3130cc40ff1
noncomputable def c1977tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1977tll c1977tlr
noncomputable def c1977trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3cb33320fccb3f320f0cb3c3233f343032cc0c83332
noncomputable def c1977trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c00030cc0c0f030f03833ceccfcb3ff20c0383fce
noncomputable def c1977tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c1977trl c1977trr
noncomputable def c1977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1977tl c1977tr
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1977t⟩
theorem c1977tll_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tll.values = true := by
  decide +kernel
theorem c1977tlr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tlr.values = true := by
  decide +kernel
theorem c1977tl_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1977tll c1977tlr (by decide +kernel) c1977tll_closed c1977tlr_closed
theorem c1977trl_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trl.values = true := by
  decide +kernel
theorem c1977trr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trr.values = true := by
  decide +kernel
theorem c1977tr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c1977trl c1977trr (by decide +kernel) c1977trl_closed c1977trr_closed
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1977tl c1977tr (by decide +kernel) c1977tl_closed c1977tr_closed
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 521037537
noncomputable def c1978tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c4cffc000c4c3fc333f003fc03ff0c0fc0ffc000fc0cfc00030003c003f003fc00cfc
noncomputable def c1978tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3cd30334cccd30c34c00d33034cf0d00fc4cf31003c4c331330c4033103cc40ff1
noncomputable def c1978tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c1978tll c1978tlr
noncomputable def c1978trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f20f3cb3cf20c3c83f32cfccb30f20ccc83c32cf0cb303233f343032030cb3332
noncomputable def c1978trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f030cc0c0f030c00c33ce0ff383c030c3380c0e0f038000e0ffcb3ff20c0383cce
noncomputable def c1978tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c1978trl c1978trr
noncomputable def c1978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1978tl c1978tr
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1978t⟩
theorem c1978tll_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978tll.values = true := by
  decide +kernel
theorem c1978tlr_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978tlr.values = true := by
  decide +kernel
theorem c1978tl_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c1978tll c1978tlr (by decide +kernel) c1978tll_closed c1978tlr_closed
theorem c1978trl_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978trl.values = true := by
  decide +kernel
theorem c1978trr_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978trr.values = true := by
  decide +kernel
theorem c1978tr_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c1978trl c1978trr (by decide +kernel) c1978trl_closed c1978trr_closed
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1978tl c1978tr (by decide +kernel) c1978tl_closed c1978tr_closed
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 585037537
noncomputable def c1979tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4c031330c4cf31303f0ccfc000c033f00ffc0cffc
noncomputable def c1979tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c3c0e0000c0c03ccfcb3ff2cc0cb3c32cfcc8300e
noncomputable def c1979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1979tl c1979tr
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1979t⟩
theorem c1979tl_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979tl.values = true := by
  decide +kernel
theorem c1979tr_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979tr.values = true := by
  decide +kernel
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1979tl c1979tr (by decide +kernel) c1979tl_closed c1979tr_closed
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 713037537
noncomputable def c1980t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc0fcdcc0c8300e303f0c031000c033f00ffc000f1
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1980t⟩
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 2) c1980t.values = true := by
  decide +kernel
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 841037537
noncomputable def c1981tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cd03f340ff1300c400f13033433fc03ff00ff0000c033f0303f03ffc
noncomputable def c1981tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc3f330cf383fce0cccc3ff23ffc833f2cc0c8f0f23cfc8300e
noncomputable def c1981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1981tl c1981tr
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1981t⟩
theorem c1981tl_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981tl.values = true := by
  decide +kernel
theorem c1981tr_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981tr.values = true := by
  decide +kernel
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1981tl c1981tr (by decide +kernel) c1981tl_closed c1981tr_closed
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 1033037537
noncomputable def c1982tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fc33ff0c0fc033f0ccfc0cfc03ff0000c00cf000fc000fc
noncomputable def c1982tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0d30334c00d33034c30d003c403f1330c4c33133cc40ff1
noncomputable def c1982tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1982tll c1982tlr
noncomputable def c1982trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f2cffcb3f32cc3cb3cf2cc0cb3c3230f340fcd33f373332
noncomputable def c1982trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc3c330cccc0f330cf383fce0f03830ce0f3383033
noncomputable def c1982tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1982trl c1982trr
noncomputable def c1982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1982tl c1982tr
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1982t⟩
theorem c1982tll_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982tll.values = true := by
  decide +kernel
theorem c1982tlr_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982tlr.values = true := by
  decide +kernel
theorem c1982tl_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1982tll c1982tlr (by decide +kernel) c1982tll_closed c1982tlr_closed
theorem c1982trl_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982trl.values = true := by
  decide +kernel
theorem c1982trr_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982trr.values = true := by
  decide +kernel
theorem c1982tr_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1982trl c1982trr (by decide +kernel) c1982trl_closed c1982trr_closed
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1982tl c1982tr (by decide +kernel) c1982tl_closed c1982tr_closed
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 1097037537
noncomputable def c1983tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f133cc400f1330c4cffc300c4c331333f33ff0303f333f0000c033f00ffc0c3fc
noncomputable def c1983tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f34cfcd33334c0cd03334c3cd33c34cc0d30c34cff1333c4c3f13003400cd
noncomputable def c1983tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1983tll c1983tlr
noncomputable def c1983trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc383f0ecf03b300e0f038330ecffcb3cf2ccfcb3f32cf0cb3332cc3c8300e
noncomputable def c1983trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf3f33ccccc03330cccc0f330f0cc3033cc0cf33cecc33b3ccecff3b3c33
noncomputable def c1983tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c1983trl c1983trr
noncomputable def c1983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1983tl c1983tr
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1983t⟩
theorem c1983tll_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983tll.values = true := by
  decide +kernel
theorem c1983tlr_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983tlr.values = true := by
  decide +kernel
theorem c1983tl_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1983tll c1983tlr (by decide +kernel) c1983tll_closed c1983tlr_closed
theorem c1983trl_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983trl.values = true := by
  decide +kernel
theorem c1983trr_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983trr.values = true := by
  decide +kernel
theorem c1983tr_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c1983trl c1983trr (by decide +kernel) c1983trl_closed c1983trr_closed
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1983tl c1983tr (by decide +kernel) c1983tl_closed c1983tr_closed
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 1161037537
noncomputable def c1984tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c4c3fc33ff0c0310ffc0c0fc000c003f00cfc0ccfc
noncomputable def c1984tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcd30334cccd30f34030d33cc400f103fc40f0d
noncomputable def c1984tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c1984tll c1984tlr
noncomputable def c1984trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f2cc3c80cf2cf3cb3f32cc0cb3c32cccc800f2
noncomputable def c1984trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33030cc333303ccc33ce0c0383c0e033383fce
noncomputable def c1984tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c1984trl c1984trr
noncomputable def c1984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1984tl c1984tr
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1984t⟩
theorem c1984tll_closed : every (GhostNGram.checkLocal c1984M c1984S 2) c1984tll.values = true := by
  decide +kernel
theorem c1984tlr_closed : every (GhostNGram.checkLocal c1984M c1984S 2) c1984tlr.values = true := by
  decide +kernel
theorem c1984tl_closed : every (GhostNGram.checkLocal c1984M c1984S 2) c1984tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c1984tll c1984tlr (by decide +kernel) c1984tll_closed c1984tlr_closed
theorem c1984trl_closed : every (GhostNGram.checkLocal c1984M c1984S 2) c1984trl.values = true := by
  decide +kernel
theorem c1984trr_closed : every (GhostNGram.checkLocal c1984M c1984S 2) c1984trr.values = true := by
  decide +kernel
theorem c1984tr_closed : every (GhostNGram.checkLocal c1984M c1984S 2) c1984tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c1984trl c1984trr (by decide +kernel) c1984trl_closed c1984trr_closed
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 2) c1984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1984tl c1984tr (by decide +kernel) c1984tl_closed c1984tr_closed
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 1225037537
noncomputable def c1985t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff30c0380f33033cc00f103f34c0fc000c033f0300c73032
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1985t⟩
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985t.values = true := by
  decide +kernel
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 1289077537
noncomputable def c1986t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf03ff730320c038c031000c033f0303f000f1
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1986t⟩
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 2) c1986t.values = true := by
  decide +kernel
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 2569077537
noncomputable def c1987t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3f33cf0c038cffdcc0cb300f303f4c031003c733f0000c033f0303f00ffd
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1987t⟩
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987t.values = true := by
  decide +kernel
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 14089077537
noncomputable def c1988tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fc0c3f03ff0cffc0f03c0cfc333f0000c0f030fc0c00ff0
noncomputable def c1988tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ffc3fff00ffc33ff03ffc0cff333fc3c3f003fc30ff0f3fc
noncomputable def c1988tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209148) c1988tll c1988tlr
noncomputable def c1988trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffdcc0cbf0fd30ff40ffd0c3f730fd003c40ff1303f4f0fd
noncomputable def c1988trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfffc33ffccffc3fff3c0fff03f0cf383fcecc0ff30ff
noncomputable def c1988tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1988trl c1988trr
noncomputable def c1988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1988tl c1988tr
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1988t⟩
theorem c1988tll_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988tll.values = true := by
  decide +kernel
theorem c1988tlr_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988tlr.values = true := by
  decide +kernel
theorem c1988tl_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209148) c1988tll c1988tlr (by decide +kernel) c1988tll_closed c1988tlr_closed
theorem c1988trl_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988trl.values = true := by
  decide +kernel
theorem c1988trr_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988trr.values = true := by
  decide +kernel
theorem c1988tr_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1988trl c1988trr (by decide +kernel) c1988trl_closed c1988trr_closed
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1988tl c1988tr (by decide +kernel) c1988tl_closed c1988tr_closed
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 15369077537
noncomputable def c1989tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x435fbaeead00546ebbab404d7baeead16d79e3bab404d678eead10d79e3bab47b5e78eead0009c775dac000a03c7280002d775ca05b6e001e250000000018000015dd460005400078947b6e001e250009d775dac
noncomputable def c1989tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x78e665400000032810001ba8ca056db80002816bda03c777005400002817b6e0000a040006ebbacc9adb5dd76f1af6d775dbc6bdb1dd76f1ed7eebbab42a1b1dd76f26b6c775dbc2a1b5dd76f26b680f1ddc
noncomputable def c1989tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569792441012) c1989tll c1989tlr
noncomputable def c1989trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6dca0000e09ed7eebb6d52a0a0000e090d7eebb6d50151baedb54135eebb6d55b5fbaedb556d79e3b6d504d678edb550d79e3b6d57b5e001db1413580076c5435e001db156d780076c5015078edb55ed79e3b6d5
noncomputable def c1989trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6bdb5dd5fbca86d7757ef9adb5dd5fbe6b6c7757ef6bda03c5fbca86c7757ef6bdb1dd5fbca8680f17ef00271dd579c009d7755e76bda0002e7c002c77540e000b5dd503a6b68000b9f002603c579e6b680f17ef
noncomputable def c1989tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089678) c1989trl c1989trr
noncomputable def c1989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 116103573) c1989tl c1989tr
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1baecf1dd7758eea03c40038000), (unpackWindows 13 3 5 0x3db75b6e004ded7adaf435ed7b66b6950d04d602a00028000), c1989t⟩
theorem c1989tll_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989tll.values = true := by
  decide +kernel
theorem c1989tlr_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989tlr.values = true := by
  decide +kernel
theorem c1989tl_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569792441012) c1989tll c1989tlr (by decide +kernel) c1989tll_closed c1989tlr_closed
theorem c1989trl_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989trl.values = true := by
  decide +kernel
theorem c1989trr_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989trr.values = true := by
  decide +kernel
theorem c1989tr_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089678) c1989trl c1989trr (by decide +kernel) c1989trl_closed c1989trr_closed
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 116103573) c1989tl c1989tr (by decide +kernel) c1989tl_closed c1989tr_closed
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 20489077537
noncomputable def c1990tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4c0fd33ff0c031003c4c0fc30ff00ff0000c033f00ffc00ffc
noncomputable def c1990tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffff3fffcc3fc33ffccffc33ce0ff3b303203ff4cffd0c03b303f
noncomputable def c1990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1990tl c1990tr
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1990t⟩
theorem c1990tl_closed : every (GhostNGram.checkLocal c1990M c1990S 2) c1990tl.values = true := by
  decide +kernel
theorem c1990tr_closed : every (GhostNGram.checkLocal c1990M c1990S 2) c1990tr.values = true := by
  decide +kernel
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 2) c1990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1990tl c1990tr (by decide +kernel) c1990tl_closed c1990tr_closed
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 21769077537
noncomputable def c1991t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff03ff730320c038c031000c033f0303f000f1
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1991t⟩
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991t.values = true := by
  decide +kernel
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 73117537
noncomputable def c1992tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031003c4c3fc03ff0cffc0ffc0c0fc000c033f003fc003fc
noncomputable def c1992tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc30ff0c33ce0ff3833c333ff73032303f4c3fd03ff4300e
noncomputable def c1992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1992tl c1992tr
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1992t⟩
theorem c1992tl_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992tl.values = true := by
  decide +kernel
theorem c1992tr_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992tr.values = true := by
  decide +kernel
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1992tl c1992tr (by decide +kernel) c1992tl_closed c1992tr_closed
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 137117537
noncomputable def c1993t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c0ffdcc0c8300e300c400f1000c033f0303f003fd
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1993t⟩
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 2) c1993t.values = true := by
  decide +kernel
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 201117537
noncomputable def c1994tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca07bad00f1cd001580000a075aa0000281000a03c72c11ad00f1cd0000000006000560007894d6a8001e2535ad00f1cd0
noncomputable def c1994tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd77478e7ba51ad1e39ee9d6b478e7ba7bad1e39ee946a8001df1408a00f15e5d6a80002e77baa0000b9dd758001df1408d1e39ee9
noncomputable def c1994tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31693205) c1994tll c1994tlr
noncomputable def c1994trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd6ba03c599b5ad0000a5eeeb400029791ae80f166646b4001e8fb5dd0007a3ed50a0000e08002800060e023403c68b80041e39a4e
noncomputable def c1994trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd774005f54d1ad0017d53d6b4005f54fbad0017d53eeba03bf4cc0041e2bd5300011ccd00d1ae80efd33d6ba03bf4cc08d00efd53
noncomputable def c1994tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4101292103270) c1994trl c1994trr
noncomputable def c1994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 739405464450) c1994tl c1994tr
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3c7203c40038000), (unpackWindows 13 3 5 0x775dd6ba8d775dd775ad6b48d6808d6b54015800200028000), c1994t⟩
theorem c1994tll_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tll.values = true := by
  decide +kernel
theorem c1994tlr_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tlr.values = true := by
  decide +kernel
theorem c1994tl_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31693205) c1994tll c1994tlr (by decide +kernel) c1994tll_closed c1994tlr_closed
theorem c1994trl_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994trl.values = true := by
  decide +kernel
theorem c1994trr_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994trr.values = true := by
  decide +kernel
theorem c1994tr_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4101292103270) c1994trl c1994trr (by decide +kernel) c1994trl_closed c1994trr_closed
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 739405464450) c1994tl c1994tr (by decide +kernel) c1994tl_closed c1994tr_closed
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 393117537
noncomputable def c1995tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cf0c0fc00cf0c33c03cf33cf00cfc00cf0000c00f300f3c333f0
noncomputable def c1995tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f4ccfd300f4c33d33cf403f130fc40cf1003c4c0f1333c4cff1
noncomputable def c1995tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1995tll c1995tlr
noncomputable def c1995trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33b30ceccc383f0ecfc38300ecc038cffd30ff40ffdcc0c8330e
noncomputable def c1995trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0f3fc30cf0f33c303f0f30c30f30f3fcecf33b33ce0c30f3cc3
noncomputable def c1995tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c1995trl c1995trr
noncomputable def c1995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1995tl c1995tr
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1995t⟩
theorem c1995tll_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995tll.values = true := by
  decide +kernel
theorem c1995tlr_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995tlr.values = true := by
  decide +kernel
theorem c1995tl_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1995tll c1995tlr (by decide +kernel) c1995tll_closed c1995tlr_closed
theorem c1995trl_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995trl.values = true := by
  decide +kernel
theorem c1995trr_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995trr.values = true := by
  decide +kernel
theorem c1995tr_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c1995trl c1995trr (by decide +kernel) c1995trl_closed c1995trr_closed
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1995tl c1995tr (by decide +kernel) c1995tl_closed c1995tr_closed
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 457117537
noncomputable def c1996tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303f4ccfd03fc40f31003c40f3d300c403fc03ff00ff0000c033f0303f00331
noncomputable def c1996tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0c3fc30330c33ce0ff3833c30ffc83cf20cfcb303203ff4cffd0c3c8300e
noncomputable def c1996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1996tl c1996tr
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1996t⟩
theorem c1996tl_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996tl.values = true := by
  decide +kernel
theorem c1996tr_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996tr.values = true := by
  decide +kernel
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1996tl c1996tr (by decide +kernel) c1996tl_closed c1996tr_closed
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 521117537
noncomputable def c1997tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f0ccfc003f0c0fc0c3f0333c03cf0000c00cf0c33c33cf0
noncomputable def c1997tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf100fc4c0f1033c70cf1300c400f1033f30cfc333f300f1
noncomputable def c1997tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c1997tlll c1997tllr
noncomputable def c1997tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03d33cf43ff1cffc4c03d03fc70ff130fc433f1ccfc4cff1
noncomputable def c1997tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ff4c3fdf0ff40ffdf33f403fd303f7c0fd333f703fd
noncomputable def c1997tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249661) c1997tlrl c1997tlrr
noncomputable def c1997tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c1997tll c1997tlr
noncomputable def c1997trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ec0c3b3f320c03b300ec3cc8cf32f3ff7303203cc83f32
noncomputable def c1997trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0ce0f33b3f0e0c33b30cec3c38cf0e0cc3b330e03c383f0e
noncomputable def c1997trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c1997trll c1997trlr
noncomputable def c1997trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c30f30cffce0c30f30c33cf383fce3f33833ceccf3b3fce
noncomputable def c1997trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff0ccfc30ff0f3fc33cf0c0fc33f30c33c3ccf0f0fc3
noncomputable def c1997trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212163) c1997trrl c1997trrr
noncomputable def c1997tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c1997trl c1997trr
noncomputable def c1997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1997tl c1997tr
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 6 3 2 0x3f30ccc00), c1997t⟩
theorem c1997tlll_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997tlll.values = true := by
  decide +kernel
theorem c1997tllr_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997tllr.values = true := by
  decide +kernel
theorem c1997tll_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c1997tlll c1997tllr (by decide +kernel) c1997tlll_closed c1997tllr_closed
theorem c1997tlrl_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997tlrl.values = true := by
  decide +kernel
theorem c1997tlrr_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997tlrr.values = true := by
  decide +kernel
theorem c1997tlr_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249661) c1997tlrl c1997tlrr (by decide +kernel) c1997tlrl_closed c1997tlrr_closed
theorem c1997tl_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c1997tll c1997tlr (by decide +kernel) c1997tll_closed c1997tlr_closed
theorem c1997trll_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997trll.values = true := by
  decide +kernel
theorem c1997trlr_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997trlr.values = true := by
  decide +kernel
theorem c1997trl_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c1997trll c1997trlr (by decide +kernel) c1997trll_closed c1997trlr_closed
theorem c1997trrl_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997trrl.values = true := by
  decide +kernel
theorem c1997trrr_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997trrr.values = true := by
  decide +kernel
theorem c1997trr_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212163) c1997trrl c1997trrr (by decide +kernel) c1997trrl_closed c1997trrr_closed
theorem c1997tr_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c1997trl c1997trr (by decide +kernel) c1997trl_closed c1997trr_closed
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1997tl c1997tr (by decide +kernel) c1997tl_closed c1997tr_closed
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
noncomputable def c1998M : Machine 4 := unpackMachine4 585117537
noncomputable def c1998tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103ff4c031330c4cf31303f0ccfc000c033f00ffc0cffc
noncomputable def c1998tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c00030300c0f03cffc8300ecf0cb3f32ccfc83c0e
noncomputable def c1998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1998tl c1998tr
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1998t⟩
theorem c1998tl_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tl.values = true := by
  decide +kernel
theorem c1998tr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tr.values = true := by
  decide +kernel
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1998tl c1998tr (by decide +kernel) c1998tl_closed c1998tr_closed
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 713117537
noncomputable def c1999tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c400f103ff03ffc3fff0f0fc0cff00ff0000c033f0303f0f3fc
noncomputable def c1999tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcc33ce0ff3833f333ff73032303f4c3fd03ff4300e
noncomputable def c1999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1999tl c1999tr
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1999t⟩
theorem c1999tl_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999tl.values = true := by
  decide +kernel
theorem c1999tr_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999tr.values = true := by
  decide +kernel
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1999tl c1999tr (by decide +kernel) c1999tl_closed c1999tr_closed
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 1033117537
noncomputable def c2000tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd300c400f103fc4c0fc000c033f003fc00ffc
noncomputable def c2000tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff30ff3833f303fcc300e03ff4cffdcc0c833ce
noncomputable def c2000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2000tl c2000tr
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2000t⟩
theorem c2000tl_closed : every (GhostNGram.checkLocal c2000M c2000S 2) c2000tl.values = true := by
  decide +kernel
theorem c2000tr_closed : every (GhostNGram.checkLocal c2000M c2000S 2) c2000tr.values = true := by
  decide +kernel
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 2) c2000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2000tl c2000tr (by decide +kernel) c2000tl_closed c2000tr_closed
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 1097117537
noncomputable def c2001tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff40ff1303f4c031000c033f0303f000f1
noncomputable def c2001tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc33f303fcc33ce33ff730320c0383fce
noncomputable def c2001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2001tl c2001tr
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2001t⟩
theorem c2001tl_closed : every (GhostNGram.checkLocal c2001M c2001S 2) c2001tl.values = true := by
  decide +kernel
theorem c2001tr_closed : every (GhostNGram.checkLocal c2001M c2001S 2) c2001tr.values = true := by
  decide +kernel
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 2) c2001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2001tl c2001tr (by decide +kernel) c2001tl_closed c2001tr_closed
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 1161117537
noncomputable def c2002tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff40ff1303f403fd303f0c031000c033f003fc000f1
noncomputable def c2002tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc3fce0cfcc0ff30c03833ce33ff7303203fc80fce
noncomputable def c2002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2002tl c2002tr
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2002t⟩
theorem c2002tl_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002tl.values = true := by
  decide +kernel
theorem c2002tr_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002tr.values = true := by
  decide +kernel
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2002tl c2002tr (by decide +kernel) c2002tl_closed c2002tr_closed
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 1225117537
noncomputable def c2003t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff303ff730320c038c031000c033f0303f000f1
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2003t⟩
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003t.values = true := by
  decide +kernel
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 72997557
noncomputable def c2004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccef338c32ffc700d303b3f1c3c43f1c0c403003f30fc03c4ff1
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2004t⟩
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004t.values = true := by
  decide +kernel
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 136997557
noncomputable def c2005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c403100c00fcc3f3031
noncomputable def c2005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccef338c323fc7ff1c034c0e
noncomputable def c2005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2005tl c2005tr
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2005t⟩
theorem c2005tl_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tl.values = true := by
  decide +kernel
theorem c2005tr_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tr.values = true := by
  decide +kernel
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2005tl c2005tr (by decide +kernel) c2005tl_closed c2005tr_closed
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 200997557
noncomputable def c2006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c40fc00c00f0c3c30fc
noncomputable def c2006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33038ccef3380323fc7ff1c034c32
noncomputable def c2006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2006tl c2006tr
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2006t⟩
theorem c2006tl_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tl.values = true := by
  decide +kernel
theorem c2006tr_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tr.values = true := by
  decide +kernel
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2006tl c2006tr (by decide +kernel) c2006tl_closed c2006tr_closed
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 264997557
noncomputable def c2007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccef338c32ffc700d303b3f1c3c43f1c0c403003f30fc03c4ff1
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2007t⟩
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007t.values = true := by
  decide +kernel
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 392997557
noncomputable def c2008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc70f133c7cf1c3f303100c303003f00f1
noncomputable def c2008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f038ccef338c323fc7ff1c034c0e
noncomputable def c2008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2008tl c2008tr
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2008t⟩
theorem c2008tl_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tl.values = true := by
  decide +kernel
theorem c2008tr_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tr.values = true := by
  decide +kernel
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2008tl c2008tr (by decide +kernel) c2008tl_closed c2008tr_closed
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 456997557
noncomputable def c2009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c403100c00fcc3f3031
noncomputable def c2009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccef338c323fc7ff1c034c0e
noncomputable def c2009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2009tl c2009tr
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2009t⟩
theorem c2009tl_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tl.values = true := by
  decide +kernel
theorem c2009tr_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tr.values = true := by
  decide +kernel
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2009tl c2009tr (by decide +kernel) c2009tl_closed c2009tr_closed
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 840997557
noncomputable def c2010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccccef338c32ffc700d303b3f1c3c43f1c0c403003f30fc03c4ff1
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2010t⟩
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010t.values = true := by
  decide +kernel
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 904997557
noncomputable def c2011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc703100c00fcc3f00f1
noncomputable def c2011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc03330ccccec034c32303bcce
noncomputable def c2011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2011tl c2011tr
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2011t⟩
theorem c2011tl_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tl.values = true := by
  decide +kernel
theorem c2011tr_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tr.values = true := by
  decide +kernel
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2011tl c2011tr (by decide +kernel) c2011tl_closed c2011tr_closed
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 1032997557
noncomputable def c2012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c40fc00c00f0c3c30fc
noncomputable def c2012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccef338c323fc7ff1c034c0e
noncomputable def c2012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2012tl c2012tr
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2012t⟩
theorem c2012tl_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tl.values = true := by
  decide +kernel
theorem c2012tr_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tr.values = true := by
  decide +kernel
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2012tl c2012tr (by decide +kernel) c2012tl_closed c2012tr_closed
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 1096997557
noncomputable def c2013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccccef338c32ffc700d303b3f1c3c43f1c0c403003f30fc03c4ff1
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2013t⟩
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013t.values = true := by
  decide +kernel
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 73037557
noncomputable def c2014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc70f133c7cf1c3f303100c303003f00f1
noncomputable def c2014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cccef338c0330c8c0e3fc7ff1c037c0e
noncomputable def c2014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2014tl c2014tr
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2014t⟩
theorem c2014tl_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tl.values = true := by
  decide +kernel
theorem c2014tr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tr.values = true := by
  decide +kernel
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2014tl c2014tr (by decide +kernel) c2014tl_closed c2014tr_closed
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
noncomputable def c2015M : Machine 4 := unpackMachine4 137037557
noncomputable def c2015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc703100c00fcc3f00f1
noncomputable def c2015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fcce300cc0effc700d30c8cce
noncomputable def c2015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2015tl c2015tr
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2015t⟩
theorem c2015tl_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tl.values = true := by
  decide +kernel
theorem c2015tr_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tr.values = true := by
  decide +kernel
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2015tl c2015tr (by decide +kernel) c2015tl_closed c2015tr_closed
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 265037557
noncomputable def c2016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc703100c00fcc3f00f1
noncomputable def c2016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03000f003300cccec034c32303bcce
noncomputable def c2016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2016tl c2016tr
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2016t⟩
theorem c2016tl_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tl.values = true := by
  decide +kernel
theorem c2016tr_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tr.values = true := by
  decide +kernel
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2016tl c2016tr (by decide +kernel) c2016tl_closed c2016tr_closed
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 393037557
noncomputable def c2017tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0c37c00df303433f130cc400f10ffc4c031333f0c3fc0f0f00030030c0303c303f0cc31
noncomputable def c2017tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cc0cfc0300c0cf3ce3c338fcce3c00c300ecc3cb3cf2cf0cbc0cdf33373032cccc83c0e
noncomputable def c2017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c2017tl c2017tr
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c2017t⟩
theorem c2017tl_closed : every (GhostNGram.checkLocal c2017M c2017S 2) c2017tl.values = true := by
  decide +kernel
theorem c2017tr_closed : every (GhostNGram.checkLocal c2017M c2017S 2) c2017tr.values = true := by
  decide +kernel
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 2) c2017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c2017tl c2017tr (by decide +kernel) c2017tl_closed c2017tr_closed
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
noncomputable def c2018M : Machine 4 := unpackMachine4 521037557
noncomputable def c2018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f100c703100c00fcc3f00f1
noncomputable def c2018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cccef338c03c038c0ec034c32003bc0e
noncomputable def c2018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2018tl c2018tr
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2018t⟩
theorem c2018tl_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tl.values = true := by
  decide +kernel
theorem c2018tr_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tr.values = true := by
  decide +kernel
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2018tl c2018tr (by decide +kernel) c2018tl_closed c2018tr_closed
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
