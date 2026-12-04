import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c1780M : Machine 4 := unpackMachine4 8996237457
noncomputable def c1780tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0xadf918ad7002434ab74adf818ad71facc99f54009818ad70026462b5c7eb89a7d5000226891426b89a7d5291c0003000000000c0051c00030000031024509acc99f54
noncomputable def c1780tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x98225da6b7e08976926b8a455849acc815617eb3205585fae29156126b003a526ba400cc1d0090cc75040022385010000031404000c285010050033075fac00e949
noncomputable def c1780tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 186767420276) c1780tll c1780tlr
noncomputable def c1780trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x592268eab543326827dd00348c801433102a25d00348c8016089a3a0050001c380262922adadf8a48ab4024c822adadf9225da6b7c331d99adf3208ab6ba400070e
noncomputable def c1780trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x26b0cc829dfac3320a726b92291fc9ae08a47f7eb82291fdfae48a47f000822389eb56489a920000cc285df5e29188a7d7320622895e29188aad58226a48002488e27
noncomputable def c1780tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 40211323018) c1780trl c1780trr
noncomputable def c1780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 642291561) c1780tl c1780tr
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 2 6 0x8a49228223200cc003000), (unpackWindows 7 2 6 0x7eb26bae9adf009005000), c1780t⟩
theorem c1780tll_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tll.values = true := by
  decide +kernel
theorem c1780tlr_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tlr.values = true := by
  decide +kernel
theorem c1780tl_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 186767420276) c1780tll c1780tlr (by decide +kernel) c1780tll_closed c1780tlr_closed
theorem c1780trl_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780trl.values = true := by
  decide +kernel
theorem c1780trr_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780trr.values = true := by
  decide +kernel
theorem c1780tr_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 40211323018) c1780trl c1780trr (by decide +kernel) c1780trl_closed c1780trr_closed
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 642291561) c1780tl c1780tr (by decide +kernel) c1780tl_closed c1780tr_closed
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 8996237477
noncomputable def c1781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f30f8f3e3008ccd3f34f0200c7ff000f3f3000c3c30f3c00f1
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1781t⟩
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781t.values = true := by
  decide +kernel
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 8996237537
noncomputable def c1782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfc0ff3f3c00f3c3c33f3cf00fc3f3000c3c3003c3ff0
noncomputable def c1782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0c3cf3e3c08c3e33f8ccd3f340f1fff00310fc4c02
noncomputable def c1782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1782tl c1782tr
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1782t⟩
theorem c1782tl_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782tl.values = true := by
  decide +kernel
theorem c1782tr_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782tr.values = true := by
  decide +kernel
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1782tl c1782tr (by decide +kernel) c1782tl_closed c1782tr_closed
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 8996237557
noncomputable def c1783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f30f8f3e3008ccd3f34f0200c7ff000f3f3000c3c30f3c00f1
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1783t⟩
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783t.values = true := by
  decide +kernel
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 8996237577
noncomputable def c1784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc7ff000f3f3000c3c300cc3cf0
noncomputable def c1784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc3e3cf8f023334fcd30080c2
noncomputable def c1784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1784tl c1784tr
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1784t⟩
theorem c1784tl_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784tl.values = true := by
  decide +kernel
theorem c1784tr_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784tr.values = true := by
  decide +kernel
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1784tl c1784tr (by decide +kernel) c1784tl_closed c1784tr_closed
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 9060397217
noncomputable def c1785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ff000c7f3000c3c300cc3cf0
noncomputable def c1785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf3e000cf023334fcd3008c3e
noncomputable def c1785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1785tl c1785tr
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1785t⟩
theorem c1785tl_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tl.values = true := by
  decide +kernel
theorem c1785tr_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tr.values = true := by
  decide +kernel
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1785tl c1785tr (by decide +kernel) c1785tl_closed c1785tr_closed
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 9124397217
noncomputable def c1786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3433103c400df3c3ff000c3c30fcc0031
noncomputable def c1786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30f8f3e000ccc23f34c023c08fc2
noncomputable def c1786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1786tl c1786tr
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1786t⟩
theorem c1786tl_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786tl.values = true := by
  decide +kernel
theorem c1786tr_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786tr.values = true := by
  decide +kernel
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1786tl c1786tr (by decide +kernel) c1786tl_closed c1786tr_closed
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 9380397217
noncomputable def c1787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf3e000cf023f34c0230f800d00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1787t⟩
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787t.values = true := by
  decide +kernel
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 9764397217
noncomputable def c1788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3034f0d3cc40f10037ff000c7f3000c3c30f3c0c31
noncomputable def c1788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f30f8f3e00cff02f30bc023f34c023c0bfc2
noncomputable def c1788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1788tl c1788tr
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1788t⟩
theorem c1788tl_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tl.values = true := by
  decide +kernel
theorem c1788tr_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tr.values = true := by
  decide +kernel
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1788tl c1788tr (by decide +kernel) c1788tl_closed c1788tr_closed
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 10084397217
noncomputable def c1789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf3e00ccf023f34c0230f800d00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1789t⟩
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789t.values = true := by
  decide +kernel
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 10148397217
noncomputable def c1790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3433103c400df3c3ff000c3c30fcc0031
noncomputable def c1790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc3e3cf80330308cc23f34c023c08fc2
noncomputable def c1790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1790tl c1790tr
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1790t⟩
theorem c1790tl_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tl.values = true := by
  decide +kernel
theorem c1790tr_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tr.values = true := by
  decide +kernel
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1790tl c1790tr (by decide +kernel) c1790tl_closed c1790tr_closed
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 9124557217
noncomputable def c1791tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c430cd3ffc00c31003c4f0f03f3c03330000c0f0300fcc0f3f0
noncomputable def c1791tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f03c3c333e0fcf803030fc08303e0cf343fcd0cc080c3e
noncomputable def c1791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1791tl c1791tr
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1791t⟩
theorem c1791tl_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tl.values = true := by
  decide +kernel
theorem c1791tr_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tr.values = true := by
  decide +kernel
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1791tl c1791tr (by decide +kernel) c1791tl_closed c1791tr_closed
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 9380557217
noncomputable def c1792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3c3ff000c4f3000c0c30f0c3f30
noncomputable def c1792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30f8f3e0c0cf023334fcd300803e
noncomputable def c1792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1792tl c1792tr
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1792t⟩
theorem c1792tl_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792tl.values = true := by
  decide +kernel
theorem c1792tr_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792tr.values = true := by
  decide +kernel
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1792tl c1792tr (by decide +kernel) c1792tl_closed c1792tr_closed
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 9764557217
noncomputable def c1793tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcc0f330fccc03f303f0c3fc30000c0f030fc0c03330
noncomputable def c1793tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0d0c33400f10c3c43cf10c0c40c31ff3c3f3f0fffc03c31
noncomputable def c1793tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c1793tll c1793tlr
noncomputable def c1793trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f023fc08fc020cc08f3023cf34ffcd033343ccd3f334f002
noncomputable def c1793trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3c003300ccc030f3f0f8f33e3c0f80c3e0f0f8ff3e
noncomputable def c1793tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1793trl c1793trr
noncomputable def c1793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1793tl c1793tr
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1793t⟩
theorem c1793tll_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tll.values = true := by
  decide +kernel
theorem c1793tlr_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tlr.values = true := by
  decide +kernel
theorem c1793tl_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c1793tll c1793tlr (by decide +kernel) c1793tll_closed c1793tlr_closed
theorem c1793trl_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793trl.values = true := by
  decide +kernel
theorem c1793trr_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793trr.values = true := by
  decide +kernel
theorem c1793tr_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1793trl c1793trr (by decide +kernel) c1793trl_closed c1793trr_closed
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1793tl c1793tr (by decide +kernel) c1793tl_closed c1793tr_closed
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 10084557217
noncomputable def c1794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3c3ff000c4f3000c0c30f0c3f30
noncomputable def c1794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30f8f3e0cccf023334fcd300803e
noncomputable def c1794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1794tl c1794tr
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1794t⟩
theorem c1794tl_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tl.values = true := by
  decide +kernel
theorem c1794tr_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tr.values = true := by
  decide +kernel
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1794tl c1794tr (by decide +kernel) c1794tl_closed c1794tr_closed
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 10148557217
noncomputable def c1795tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd3337ff000c40f13cc3f3000c0c30f0c3cf0
noncomputable def c1795tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc3e3cf83333c080c20008c020c0803e
noncomputable def c1795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1795tl c1795tr
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1795t⟩
theorem c1795tl_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tl.values = true := by
  decide +kernel
theorem c1795tr_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tr.values = true := by
  decide +kernel
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1795tl c1795tr (by decide +kernel) c1795tl_closed c1795tr_closed
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 8996717217
noncomputable def c1796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3cf800f3c08fcd3008c3e03c7ff000c7f3000c3c30f3c0ccd
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1796t⟩
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796t.values = true := by
  decide +kernel
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 8997037217
noncomputable def c1797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf830f3cc8fcd30c8c3e03c7ff000c7f3000c3c30f3c0ccd
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1797t⟩
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797t.values = true := by
  decide +kernel
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 8997197217
noncomputable def c1798tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16286216c4002800371d2c56000dc75715800371d0000000ca0400021882810000000060005380001808ace00006000000dc8281
noncomputable def c1798tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5c563721915715a188645000a3721914b158dc86458ae2000d6e4002a188645016237216c62b88dc85b10162000d6e4b15a188645
noncomputable def c1798tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2386023712177) c1798tll c1798tlr
noncomputable def c1798trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2c5601ba288b15b90c8a25c56e432288002806e8a22c56c432289715b10c8a22c560000e39715800038e000ac432288002b90c8a2
noncomputable def c1798trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22b8806e42f0162e4310be2b8b90c42f016201b90bc058b10c42f0000c43105c000390c417000001b905e2b8b10c42f
noncomputable def c1798tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586319780002) c1798trl c1798trr
noncomputable def c1798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089550) c1798tl c1798tr
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1b9c86310c1b9086200018000), (unpackWindows 6 3 5 0x22b880b15c5658ac0028000), c1798t⟩
theorem c1798tll_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tll.values = true := by
  decide +kernel
theorem c1798tlr_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tlr.values = true := by
  decide +kernel
theorem c1798tl_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2386023712177) c1798tll c1798tlr (by decide +kernel) c1798tll_closed c1798tlr_closed
theorem c1798trl_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798trl.values = true := by
  decide +kernel
theorem c1798trr_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798trr.values = true := by
  decide +kernel
theorem c1798tr_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586319780002) c1798trl c1798trr (by decide +kernel) c1798trl_closed c1798trr_closed
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089550) c1798tl c1798tr (by decide +kernel) c1798tl_closed c1798tr_closed
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 8997357217
noncomputable def c1799tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xae639934002800381d2cd6000e075735800381d0000000ca0400039882810000000060005380001809ace00006000000e08281
noncomputable def c1799tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa01c2689735800038e000ac732688002c1cc9a25cd63839934002800038e5cd6e6399340028e0e64d2cd63839934b35800038e
noncomputable def c1799tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770335893069) c1799tll c1799tlr
noncomputable def c1799trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x166000d709735c1cc9ba2cd601c26e973580709ba2cd6c7326e9735b1cc9ba9ae6e6396c80598e0e5b29ae638396c8b35c1cc9ba
noncomputable def c1799trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26b9807072f01670731cbe6b9c1cc72f016601c1cbc059b1cc72f0000c73105c00041cc417000001c105e6b9b1cc72f
noncomputable def c1799tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661134906818) c1799trl c1799trr
noncomputable def c1799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24085325234) c1799tl c1799tr
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1c0707398e8398c7300018000), (unpackWindows 6 3 5 0x26b980b35cd659ac0028000), c1799t⟩
theorem c1799tll_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799tll.values = true := by
  decide +kernel
theorem c1799tlr_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799tlr.values = true := by
  decide +kernel
theorem c1799tl_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770335893069) c1799tll c1799tlr (by decide +kernel) c1799tll_closed c1799tlr_closed
theorem c1799trl_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799trl.values = true := by
  decide +kernel
theorem c1799trr_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799trr.values = true := by
  decide +kernel
theorem c1799tr_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661134906818) c1799trl c1799trr (by decide +kernel) c1799trl_closed c1799trr_closed
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24085325234) c1799tl c1799tr (by decide +kernel) c1799tl_closed c1799tr_closed
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 9125517217
noncomputable def c1800tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33400f1f003430cd030c4fc31000c0f030f00c7fc31
noncomputable def c1800tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30f3c30ff0c300c3cf0030cccbf3320c0fbf003
noncomputable def c1800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1800tl c1800tr
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1800t⟩
theorem c1800tl_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800tl.values = true := by
  decide +kernel
theorem c1800tr_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800tr.values = true := by
  decide +kernel
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1800tl c1800tr (by decide +kernel) c1800tl_closed c1800tr_closed
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 9189517217
noncomputable def c1801tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1cf0c4fc31ff0c40c31000c330303c0c03c31
noncomputable def c1801tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf332300cbc0320ccc830cdf0034c0cdf033730cd
noncomputable def c1801tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c1801tll c1801tlr
noncomputable def c1801trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303cc00cf003fc00c303e303cbc0f2f00f83003
noncomputable def c1801trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c3c030f30c3ff0c33cc0ff3033c30f300f
noncomputable def c1801tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209667) c1801trl c1801trr
noncomputable def c1801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c1801tl c1801tr
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1801t⟩
theorem c1801tll_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tll.values = true := by
  decide +kernel
theorem c1801tlr_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tlr.values = true := by
  decide +kernel
theorem c1801tl_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c1801tll c1801tlr (by decide +kernel) c1801tll_closed c1801tlr_closed
theorem c1801trl_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801trl.values = true := by
  decide +kernel
theorem c1801trr_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801trr.values = true := by
  decide +kernel
theorem c1801tr_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209667) c1801trl c1801trr (by decide +kernel) c1801trl_closed c1801trr_closed
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c1801tl c1801tr (by decide +kernel) c1801tl_closed c1801tr_closed
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 9765517217
noncomputable def c1802tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cd0c0c8f00d00034300dfc037f031030c40031000c0f0300c0c400f1
noncomputable def c1802tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc03c030f0003c300f3c03cf033fc0cc303efc0c83332000ccf0f3
noncomputable def c1802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1802tl c1802tr
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1802t⟩
theorem c1802tl_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802tl.values = true := by
  decide +kernel
theorem c1802tr_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802tr.values = true := by
  decide +kernel
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1802tl c1802tr (by decide +kernel) c1802tl_closed c1802tr_closed
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 9829517217
noncomputable def c1803tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb0641934002800371d2cd6000dc75735800371d0000000ca0400041882810000000060005380001809ace00006000000dc8281
noncomputable def c1803tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa01ba689735800038e000ac832688002ba0c9a25cd63741934002800038e5cd706419340028dd064d2cd63741934b35800038e
noncomputable def c1803tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770344289869) c1803tll c1803tlr
noncomputable def c1803trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9ae6c8320bc0003a0c417000001b905c059b20c82f2cd601ba709735806e9c25cd6c832708b35ba0c9c25cd6e832708000320c417
noncomputable def c1803trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26b980035bb016637416ce6b98dd05b30166000d6ec059c1905b39ae6e8320bc059806e82f9ae601ba0be6b9c1905b3
noncomputable def c1803tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24085841967) c1803trl c1803trr
noncomputable def c1803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770328021442) c1803tl c1803tr
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x37420c8006e7418c8300018000), (unpackWindows 6 3 5 0x26b980b35cd659ac0028000), c1803t⟩
theorem c1803tll_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tll.values = true := by
  decide +kernel
theorem c1803tlr_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tlr.values = true := by
  decide +kernel
theorem c1803tl_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770344289869) c1803tll c1803tlr (by decide +kernel) c1803tll_closed c1803tlr_closed
theorem c1803trl_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803trl.values = true := by
  decide +kernel
theorem c1803trr_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803trr.values = true := by
  decide +kernel
theorem c1803tr_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24085841967) c1803trl c1803trr (by decide +kernel) c1803trl_closed c1803trr_closed
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770328021442) c1803tl c1803tr (by decide +kernel) c1803tl_closed c1803tr_closed
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 10085517217
noncomputable def c1804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd00c40f13337cf000c3c30fcc3ff0
noncomputable def c1804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcf3ffcfc333cc8c3e3cfbf33
noncomputable def c1804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1804tl c1804tr
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1804t⟩
theorem c1804tl_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tl.values = true := by
  decide +kernel
theorem c1804tr_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tr.values = true := by
  decide +kernel
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1804tl c1804tr (by decide +kernel) c1804tl_closed c1804tr_closed
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 8997837237
noncomputable def c1805tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x12b48074bb862d201d2ee00000e996140000ea658b00005e9962c4ad200006012b4800030c000000006016930000180015200006018b4800030c
noncomputable def c1805tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16935e8e8d003257a3a3400c90e8e8d05a4cea3a3400c93a8e8d05a4c000e3400c900038d062d34752ee12b4d2f4bb862d34bd2ee16930e8e8d0
noncomputable def c1805tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1285488987064) c1805tlll c1805tllr
noncomputable def c1805tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x12b4d2f435c62d34bd0d718b4807435c4ad34750d718b4d1d435c5a4d7a5e3400c95e978d003243a5e3416933a978d00324ea5e3412b4807435c
noncomputable def c1805tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x18b4d1d15994ad34bc56652b4807159962d201c56652b4d1d159900003a38a052b480035990019475259000652f49640000000ca058b48003599
noncomputable def c1805tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1611090276) c1805tlrl c1805tlrr
noncomputable def c1805tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1551303801040) c1805tll c1805tlr
noncomputable def c1805trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xc58e97a255a56ea5e895695de8ea2503177a3a8956958e97a2503163a3a895695ba8ea25000a000e8956958003a255a563a3a8940c5ba8ea25
noncomputable def c1805trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28074cba001747532e800652f15c9000a0001239695800048e00017a396c400600715c95a577a5e8940c5de97a250000ea396c400651d15c9
noncomputable def c1805trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53077441061) c1805trll c1805trlr
noncomputable def c1805trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xc58e974c65a56ea5d319695de8e4c603177a393196958e974c603163a39319695ba8e4c65a56000d3180c580034c65a563a393180c5ba8e4c6
noncomputable def c1805trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x18b4d2f472f00194bd1cbd8b4d1d472f00194751cbd2b4d2f472f4ad201d1cbd8b4807472f5a577a5d3180c5de974c6000001d1c5d2b4d1d472f
noncomputable def c1805trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53077439686) c1805trrl c1805trrr
noncomputable def c1805tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1563380922) c1805trl c1805trr
noncomputable def c1805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1697807013273) c1805tl c1805tr
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x17a5dd4b8e97a5e9475003a5e8e751c3a380018000), (unpackWindows 7 3 5 0x300c5ad2b62d295a40028000), c1805t⟩
theorem c1805tlll_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tlll.values = true := by
  decide +kernel
theorem c1805tllr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tllr.values = true := by
  decide +kernel
theorem c1805tll_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1285488987064) c1805tlll c1805tllr (by decide +kernel) c1805tlll_closed c1805tllr_closed
theorem c1805tlrl_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tlrl.values = true := by
  decide +kernel
theorem c1805tlrr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tlrr.values = true := by
  decide +kernel
theorem c1805tlr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1611090276) c1805tlrl c1805tlrr (by decide +kernel) c1805tlrl_closed c1805tlrr_closed
theorem c1805tl_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1551303801040) c1805tll c1805tlr (by decide +kernel) c1805tll_closed c1805tlr_closed
theorem c1805trll_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805trll.values = true := by
  decide +kernel
theorem c1805trlr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805trlr.values = true := by
  decide +kernel
theorem c1805trl_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53077441061) c1805trll c1805trlr (by decide +kernel) c1805trll_closed c1805trlr_closed
theorem c1805trrl_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805trrl.values = true := by
  decide +kernel
theorem c1805trrr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805trrr.values = true := by
  decide +kernel
theorem c1805trr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53077439686) c1805trrl c1805trrr (by decide +kernel) c1805trrl_closed c1805trrr_closed
theorem c1805tr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1563380922) c1805trl c1805trr (by decide +kernel) c1805trl_closed c1805trr_closed
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1697807013273) c1805tl c1805tr (by decide +kernel) c1805tl_closed c1805tr_closed
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
noncomputable def c1806M : Machine 4 := unpackMachine4 8997837297
noncomputable def c1806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf3e003cf323f34c3230f80f10330031f3c0030f0c3f30ffc0ccd
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1806t⟩
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806t.values = true := by
  decide +kernel
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 8997837337
noncomputable def c1807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cc3e3cf8c323334fcd3cc8031ffc00ccfcc0030f0c0330f3c00f1
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1807t⟩
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807t.values = true := by
  decide +kernel
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 8997837357
noncomputable def c1808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33103303cc00c7cf000c3c30fcc3ff0
noncomputable def c1808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3fc8c3e3cf8f323334fcd30c8cf2
noncomputable def c1808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1808tl c1808tr
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1808t⟩
theorem c1808tl_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808tl.values = true := by
  decide +kernel
theorem c1808tr_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808tr.values = true := by
  decide +kernel
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1808tl c1808tr (by decide +kernel) c1808tl_closed c1808tr_closed
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 8997837377
noncomputable def c1809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff30031fc300ccf333cf0ffc3f3000c3c3003c3c0c
noncomputable def c1809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0c3cc3e3cf8cfe30c83320fc4ccd3f34f32
noncomputable def c1809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1809tl c1809tr
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1809t⟩
theorem c1809tl_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tl.values = true := by
  decide +kernel
theorem c1809tr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tr.values = true := by
  decide +kernel
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1809tl c1809tr (by decide +kernel) c1809tl_closed c1809tr_closed
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 8997837437
noncomputable def c1810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc3e3cf8c3203c4ccd3f34f32
noncomputable def c1810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1810tl c1810tr
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1810t⟩
theorem c1810tl_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810tl.values = true := by
  decide +kernel
theorem c1810tr_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810tr.values = true := by
  decide +kernel
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1810tl c1810tr (by decide +kernel) c1810tl_closed c1810tr_closed
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 8997837457
noncomputable def c1811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d03f003103c7cf000c3c30fcc3ff0
noncomputable def c1811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf3e003cf323334fcd30c8c3e
noncomputable def c1811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1811tl c1811tr
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1811t⟩
theorem c1811tl_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tl.values = true := by
  decide +kernel
theorem c1811tr_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tr.values = true := by
  decide +kernel
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1811tl c1811tr (by decide +kernel) c1811tl_closed c1811tr_closed
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 8997837477
noncomputable def c1812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f30f8f3e30c8ccd3f34f3200c7ff003f3f3000c3c30f3c00f1
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1812t⟩
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812t.values = true := by
  decide +kernel
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 8997837537
noncomputable def c1813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc3ff0cfcfcf00fcf3f03f0ffc3f3000c3c30f3c3c3c
noncomputable def c1813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff830f30f8f3e33f8fcd30c83f100c40f13334f32
noncomputable def c1813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1813tl c1813tr
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1813t⟩
theorem c1813tl_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813tl.values = true := by
  decide +kernel
theorem c1813tr_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813tr.values = true := by
  decide +kernel
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1813tl c1813tr (by decide +kernel) c1813tl_closed c1813tr_closed
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 8997837557
noncomputable def c1814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7f3c03f3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c1814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf3e33f8ffe30c8f320fc4ccd3f34c3e
noncomputable def c1814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1814tl c1814tr
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1814t⟩
theorem c1814tl_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814tl.values = true := by
  decide +kernel
theorem c1814tr_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814tr.values = true := by
  decide +kernel
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1814tl c1814tr (by decide +kernel) c1814tl_closed c1814tr_closed
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 8997837577
noncomputable def c1815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0031fcf00fcf3f03f0ffc3f3000c3c30f3c3c3c
noncomputable def c1815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0c3cc3e3cf8cfe30c8f320fc4ccd3f343f2
noncomputable def c1815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1815tl c1815tr
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1815t⟩
theorem c1815tl_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815tl.values = true := by
  decide +kernel
theorem c1815tr_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815tr.values = true := by
  decide +kernel
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1815tl c1815tr (by decide +kernel) c1815tl_closed c1815tr_closed
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 9125997217
noncomputable def c1816tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3340c31003c40cf13f3c0f3f0000c0f0303c3c0fff0
noncomputable def c1816tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c3f3e00c0c030f0fcc8303e0cf343fcd0ccc8333e
noncomputable def c1816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1816tl c1816tr
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1816t⟩
theorem c1816tl_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816tl.values = true := by
  decide +kernel
theorem c1816tr_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816tr.values = true := by
  decide +kernel
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1816tl c1816tr (by decide +kernel) c1816tl_closed c1816tr_closed
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 9381997217
noncomputable def c1817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf3e0c0cf323f34c3230f80cd00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1817t⟩
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817t.values = true := by
  decide +kernel
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 9509997217
noncomputable def c1818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33403103c7cf000c3c30fcc3ff0
noncomputable def c1818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf3e0c0cf323f3403230c8c3e
noncomputable def c1818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1818tl c1818tr
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1818t⟩
theorem c1818tl_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tl.values = true := by
  decide +kernel
theorem c1818tr_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tr.values = true := by
  decide +kernel
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1818tl c1818tr (by decide +kernel) c1818tl_closed c1818tr_closed
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 9765997217
noncomputable def c1819tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f0ff3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c1819tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3343cf10303430cd0f0c400f1fffc03031030c430f1
noncomputable def c1819tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c1819tll c1819tlr
noncomputable def c1819trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc833323ccc83f323ff34f0320f334fccd3cf34fc32
noncomputable def c1819trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c033300c3c330f3ccf8ff3e3c0f83c3e3f0f80033
noncomputable def c1819tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1819trl c1819trr
noncomputable def c1819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1819tl c1819tr
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1819t⟩
theorem c1819tll_closed : every (GhostNGram.checkLocal c1819M c1819S 2) c1819tll.values = true := by
  decide +kernel
theorem c1819tlr_closed : every (GhostNGram.checkLocal c1819M c1819S 2) c1819tlr.values = true := by
  decide +kernel
theorem c1819tl_closed : every (GhostNGram.checkLocal c1819M c1819S 2) c1819tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c1819tll c1819tlr (by decide +kernel) c1819tll_closed c1819tlr_closed
theorem c1819trl_closed : every (GhostNGram.checkLocal c1819M c1819S 2) c1819trl.values = true := by
  decide +kernel
theorem c1819trr_closed : every (GhostNGram.checkLocal c1819M c1819S 2) c1819trr.values = true := by
  decide +kernel
theorem c1819tr_closed : every (GhostNGram.checkLocal c1819M c1819S 2) c1819tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1819trl c1819trr (by decide +kernel) c1819trl_closed c1819trr_closed
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 2) c1819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1819tl c1819tr (by decide +kernel) c1819tl_closed c1819tr_closed
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 10085997217
noncomputable def c1820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf3e0cccf323f34c3230f80cd00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1820t⟩
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820t.values = true := by
  decide +kernel
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 8998157257
noncomputable def c1821tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03c430cd003c4fc31ff0c4c0f10f0c7f30c030c4330c000c0f0303cc333c31
noncomputable def c1821tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc30ff0c3ffcfecf3f8fcfe00c3f303e033fbf3320ccc8f3320c0f83cfe
noncomputable def c1821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1821tl c1821tr
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1821t⟩
theorem c1821tl_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821tl.values = true := by
  decide +kernel
theorem c1821tr_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821tr.values = true := by
  decide +kernel
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1821tl c1821tr (by decide +kernel) c1821tl_closed c1821tr_closed
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 8998157337
noncomputable def c1822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310030c0c3c33cf000c3c30fcc3ff0
noncomputable def c1822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf3e03f8f323334fcd30c8c3e
noncomputable def c1822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1822tl c1822tr
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1822t⟩
theorem c1822tl_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tl.values = true := by
  decide +kernel
theorem c1822tr_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tr.values = true := by
  decide +kernel
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1822tl c1822tr (by decide +kernel) c1822tl_closed c1822tr_closed
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 8998157397
noncomputable def c1823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13030f0c00c7cf000c3c30fcc3ff0
noncomputable def c1823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0fe003cc3e3f34c323cc8f3e
noncomputable def c1823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1823tl c1823tr
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1823t⟩
theorem c1823tl_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tl.values = true := by
  decide +kernel
theorem c1823tr_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tr.values = true := by
  decide +kernel
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1823tl c1823tr (by decide +kernel) c1823tl_closed c1823tr_closed
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 8998157437
noncomputable def c1824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf3e03f8f323334fcd30c8c3e
noncomputable def c1824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1824tl c1824tr
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1824t⟩
theorem c1824tl_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tl.values = true := by
  decide +kernel
theorem c1824tr_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tr.values = true := by
  decide +kernel
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1824tl c1824tr (by decide +kernel) c1824tl_closed c1824tr_closed
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 8998157457
noncomputable def c1825tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x311428100014450a040000003281001601ca37171580728dc00003930a05715c9888dc00168a223722f3800018000000000600053800018000172622371715a2888dc
noncomputable def c1825tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5d1144455c574451114005b114445001639311157158e4c4455c56c4511162b8b1147a102e34451e862b88e4c7a15c5e000e4740b88e4c7a102e2c451e862b8d1147a1
noncomputable def c1825tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671103261) c1825tll c1825tlr
noncomputable def c1825trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22b8d1175be02e2395d6fa2b8b1175be5c5e01caec80b8b1175be02e3445d6f800051175960000395d659717800038e8ae2000df24002800038e0000c45d6580028072bb2
noncomputable def c1825trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb8807263f8ae201c98fc0b8a288a2f8ae326228bc0002288a2f8ae28a228bc0000072617000126228bc002a288bd2000b2622f49717c988bd25c5e8a22f480b8c988a2f
noncomputable def c1825tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2386003588542) c1825trl c1825trr
noncomputable def c1825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49526355913) c1825tl c1825tr
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xa228c4500390e4c451126200018000), (unpackWindows 7 3 5 0x115c40b8ae2f5c56002c0028000), c1825t⟩
theorem c1825tll_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825tll.values = true := by
  decide +kernel
theorem c1825tlr_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825tlr.values = true := by
  decide +kernel
theorem c1825tl_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671103261) c1825tll c1825tlr (by decide +kernel) c1825tll_closed c1825tlr_closed
theorem c1825trl_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825trl.values = true := by
  decide +kernel
theorem c1825trr_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825trr.values = true := by
  decide +kernel
theorem c1825tr_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2386003588542) c1825trl c1825trr (by decide +kernel) c1825trl_closed c1825trr_closed
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49526355913) c1825tl c1825tr (by decide +kernel) c1825tl_closed c1825tr_closed
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 8998157477
noncomputable def c1826tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x9822adb002648ab6cb5f822ad709b62929547ed8a4a552d7e48ab5c26d320a5509b400e94c7ed003a53291c0003000000000c0051c0003000090cc7511fb4c82954
noncomputable def c1826tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x89b245801433112ab690001c3ad7e2922b50050001c38000c44916b5f3208ad6da400cc1d0093208ad40022385010000031404000c2850100500330740262922b5
noncomputable def c1826tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 195357251996) c1826tll c1826tlr
noncomputable def c1826trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x26d8977e99fb625dfa6b698225e489ae29158a7eb8a4562ada648979226b320562802434ed76b690cc9e08016489b3a25d0034cc8016089b3ab5f0d3b599facc8158a
noncomputable def c1826trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x26d0cc829dfb43320a726d92291fc9b608a47f7ed82291fdfb648a47f000822389ed7e456dae0000cc285ed7e056dae7ed3277e98026056dae009915b6b8002488e27
noncomputable def c1826tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 41687834534) c1826trl c1826trr
noncomputable def c1826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 134821761842) c1826tl c1826tr
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 2 6 0x8a49228223200cc003000), (unpackWindows 7 2 6 0x7ed26db69b5f009005000), c1826t⟩
theorem c1826tll_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tll.values = true := by
  decide +kernel
theorem c1826tlr_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tlr.values = true := by
  decide +kernel
theorem c1826tl_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 195357251996) c1826tll c1826tlr (by decide +kernel) c1826tll_closed c1826tlr_closed
theorem c1826trl_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826trl.values = true := by
  decide +kernel
theorem c1826trr_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826trr.values = true := by
  decide +kernel
theorem c1826tr_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 41687834534) c1826trl c1826trr (by decide +kernel) c1826trl_closed c1826trr_closed
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 134821761842) c1826tl c1826tr (by decide +kernel) c1826tl_closed c1826tr_closed
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 8998157537
noncomputable def c1827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f03fc03f0f3cfcf0cfc30f03f0ffc3f3000c3c30f3c3c3c
noncomputable def c1827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff830f03f8c3e3cf8cfe30c8ccd3f340f1fff00310fc4f32
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1827t⟩
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tl.values = true := by
  decide +kernel
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tr.values = true := by
  decide +kernel
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 8998157577
noncomputable def c1828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf3e03f8f323334fcd30c8c3e
noncomputable def c1828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1828tl c1828tr
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1828t⟩
theorem c1828tl_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tl.values = true := by
  decide +kernel
theorem c1828tr_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tr.values = true := by
  decide +kernel
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1828tl c1828tr (by decide +kernel) c1828tl_closed c1828tr_closed
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 8998157597
noncomputable def c1829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc40f133f0ffc00c7ff030f3f3000c3c30f3c0f3c
noncomputable def c1829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf03f83fe0c3cff230f8f323f34c3233c8f3e
noncomputable def c1829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1829tl c1829tr
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1829t⟩
theorem c1829tl_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tl.values = true := by
  decide +kernel
theorem c1829tr_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tr.values = true := by
  decide +kernel
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1829tl c1829tr (by decide +kernel) c1829tl_closed c1829tr_closed
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 8998317217
noncomputable def c1830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c433103c7cf000c3c30fcc3ff0
noncomputable def c1830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3cf830f033cff230c8f3233c8c3e
noncomputable def c1830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1830tl c1830tr
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1830t⟩
theorem c1830tl_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tl.values = true := by
  decide +kernel
theorem c1830tr_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tr.values = true := by
  decide +kernel
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1830tl c1830tr (by decide +kernel) c1830tl_closed c1830tr_closed
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 10275437217
noncomputable def c1831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0c3c0023334fcd30fbcf0ffc033000c3c30fcc00f1
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1831t⟩
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  decide +kernel
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 10403597217
noncomputable def c1832tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc008c00d0c33730cd00cc4c331000c0f030300c400f1
noncomputable def c1832tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30f0c00f300300c3f30c20f00b3c020c308303e
noncomputable def c1832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c1832tl c1832tr
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1832t⟩
theorem c1832tl_closed : every (GhostNGram.checkLocal c1832M c1832S 2) c1832tl.values = true := by
  decide +kernel
theorem c1832tr_closed : every (GhostNGram.checkLocal c1832M c1832S 2) c1832tr.values = true := by
  decide +kernel
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 2) c1832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c1832tl c1832tr (by decide +kernel) c1832tl_closed c1832tr_closed
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 10467597217
noncomputable def c1833tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3000830020c33700f13003730cd30cc40331c0cc70031000c0f030300c400f1
noncomputable def c1833tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3030f30c3f30030c0f8300300c3f3c020c308cc020300b0c020f00b30c2
noncomputable def c1833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c1833tl c1833tr
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c1833t⟩
theorem c1833tl_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tl.values = true := by
  decide +kernel
theorem c1833tr_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tr.values = true := by
  decide +kernel
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c1833tl c1833tr (by decide +kernel) c1833tl_closed c1833tr_closed
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 10531597217
noncomputable def c1834tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc02c03c4c00d0c3370331000c0f03000cc400f1
noncomputable def c1834tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3030f3000c300300c3c00033300830c20c0fb0003
noncomputable def c1834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199682) c1834tl c1834tr
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c1834t⟩
theorem c1834tl_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tl.values = true := by
  decide +kernel
theorem c1834tr_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tr.values = true := by
  decide +kernel
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199682) c1834tl c1834tr (by decide +kernel) c1834tl_closed c1834tr_closed
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 10723597217
noncomputable def c1835tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc334300200034c00d0c334033130cc40031000c0f030300c400f1
noncomputable def c1835tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f30c3c00030c00f30030c30b30c2030083c02cf008303e
noncomputable def c1835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c1835tl c1835tr
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1835t⟩
theorem c1835tl_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tl.values = true := by
  decide +kernel
theorem c1835tr_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tr.values = true := by
  decide +kernel
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c1835tl c1835tr (by decide +kernel) c1835tl_closed c1835tr_closed
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 10787597217
noncomputable def c1836t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f0c00c0303000f80c020c308303e0033400f130034f030000c0303000cc430cd
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1836t⟩
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 2) c1836t.values = true := by
  decide +kernel
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 10851597217
noncomputable def c1837tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x830023003430cdcc334033130cc40031000c0f030300c400f1
noncomputable def c1837tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc30fcc00c000f3003f30c20c0fb3c02030083c020c3083003
noncomputable def c1837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c1837tl c1837tr
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1837t⟩
theorem c1837tl_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837tl.values = true := by
  decide +kernel
theorem c1837tr_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837tr.values = true := by
  decide +kernel
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c1837tl c1837tr (by decide +kernel) c1837tl_closed c1837tr_closed
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 10979597217
noncomputable def c1838t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303300c3c0c020c308303e003c4c00d000c0f03000cc430cd
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1838t⟩
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838t.values = true := by
  decide +kernel
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 11043597217
noncomputable def c1839tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330cdcc008c00df0cc400f10c334f03100cc4c031000c0f030f00c4c331
noncomputable def c1839tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc30ff0c3f30330c0f8303300c3ffc020c30b3c02030083c023f00b30c2
noncomputable def c1839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c1839tl c1839tr
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1839t⟩
theorem c1839tl_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839tl.values = true := by
  decide +kernel
theorem c1839tr_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839tr.values = true := by
  decide +kernel
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c1839tl c1839tr (by decide +kernel) c1839tl_closed c1839tr_closed
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 11107597217
noncomputable def c1840tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3373002003c4c00d0c334033130cc4c031000c0f030f00c7c331
noncomputable def c1840tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c3fc30f0c0cf303300c3c30c2cc30b3c02030083c023f008303e
noncomputable def c1840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c1840tl c1840tr
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c1840t⟩
theorem c1840tl_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tl.values = true := by
  decide +kernel
theorem c1840tr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tr.values = true := by
  decide +kernel
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c1840tl c1840tr (by decide +kernel) c1840tl_closed c1840tr_closed
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 11171597217
noncomputable def c1841t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03300c3c30330c308303e3c0ccc00d0c3340331000c0f030003c40c02
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1841t⟩
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841t.values = true := by
  decide +kernel
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 11363597217
noncomputable def c1842tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc4fcf03cfc0fff03ccc0ff30000c0f0303f0c0f0f0
noncomputable def c1842tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333400cd3033430cd33034c30d003c40cf130034cf0d
noncomputable def c1842tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c1842tll c1842tlr
noncomputable def c1842trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0830c20f30833c233f343fcd0f334c3cd0cf340c02
noncomputable def c1842trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c33330fccc030f0c0cc3c330f0f8333e0fcf80333
noncomputable def c1842tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1842trl c1842trr
noncomputable def c1842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1842tl c1842tr
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1842t⟩
theorem c1842tll_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tll.values = true := by
  decide +kernel
theorem c1842tlr_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tlr.values = true := by
  decide +kernel
theorem c1842tl_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c1842tll c1842tlr (by decide +kernel) c1842tll_closed c1842tlr_closed
theorem c1842trl_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842trl.values = true := by
  decide +kernel
theorem c1842trr_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842trr.values = true := by
  decide +kernel
theorem c1842tr_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1842trl c1842trr (by decide +kernel) c1842trl_closed c1842trr_closed
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1842tl c1842tr (by decide +kernel) c1842tl_closed c1842tr_closed
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 11491597217
noncomputable def c1843t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f0033c303e00c0830c20c0ccc00d0c3340331000c0f030003c40c02
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1843t⟩
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843t.values = true := by
  decide +kernel
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 10403757217
noncomputable def c1844t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30300c3c003e00c0800c20c0f800cd0c334f030000c03030003c40c02
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1844t⟩
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844t.values = true := by
  decide +kernel
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 10467757217
noncomputable def c1845t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30300c3c003e00c0800c20c0f800cd0c334f030000c03030003c40c02
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1845t⟩
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 2) c1845t.values = true := by
  decide +kernel
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 10531757217
noncomputable def c1846t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3c00c30003c303e00308003e00c0c0c020c3340002003c400300c0c0f030003340302
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1846t⟩
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846t.values = true := by
  decide +kernel
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 10659757217
noncomputable def c1847tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd392d6b5b634e480036d8d39201b5b634e48dad6d804d201db3401348db6cd0000000006000548000180d3920000600134b5b6cd0
noncomputable def c1847tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x98ed9b25369c01b6c94da70dadb25369cd6b6c940028003b25000cdb523a0000000328100016a46664da70003b25
noncomputable def c1847tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 820857064) c1847tll c1847tlr
noncomputable def c1847trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6d000375a000d6cdb4a80098ed44c60026db51318da7000048e00003b28c0800066ca302000a00012380030076d2a
noncomputable def c1847trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5b3654f01b401da8ec06d0db6a3b01b4d6da8ecda735b64e601b4db65d68da700764e6369c36d93980000076517
noncomputable def c1847tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 29275035482) c1847trl c1847trr
noncomputable def c1847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2607651621) c1847tl c1847tr
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x36d91db36cd9adb0db600ecdb5076a35ad1b5a01b40018000), (unpackWindows 6 3 5 0x6d0013369c00180028000), c1847t⟩
theorem c1847tll_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tll.values = true := by
  decide +kernel
theorem c1847tlr_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tlr.values = true := by
  decide +kernel
theorem c1847tl_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 820857064) c1847tll c1847tlr (by decide +kernel) c1847tll_closed c1847tlr_closed
theorem c1847trl_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847trl.values = true := by
  decide +kernel
theorem c1847trr_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847trr.values = true := by
  decide +kernel
theorem c1847tr_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 29275035482) c1847trl c1847trr (by decide +kernel) c1847trl_closed c1847trr_closed
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2607651621) c1847tl c1847tr (by decide +kernel) c1847tl_closed c1847tr_closed
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 10723757217
noncomputable def c1848tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0c400f10f0c73c313f0c70c31330c4f030000c03030030c7cc31
noncomputable def c1848tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c023f008cc02f30083c02cc3340c020033700cd0c3370c02
noncomputable def c1848tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1848tll c1848tlr
noncomputable def c1848trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c230308f302fcc0800c2f0c08330200c0b030230c0b3302
noncomputable def c1848trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30ff0c3fc30300c3f030f00c0f0303000fb003e0c0f8c303
noncomputable def c1848tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245954) c1848trl c1848trr
noncomputable def c1848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261122) c1848tl c1848tr
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1848t⟩
theorem c1848tll_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tll.values = true := by
  decide +kernel
theorem c1848tlr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tlr.values = true := by
  decide +kernel
theorem c1848tl_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1848tll c1848tlr (by decide +kernel) c1848tll_closed c1848tlr_closed
theorem c1848trl_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848trl.values = true := by
  decide +kernel
theorem c1848trr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848trr.values = true := by
  decide +kernel
theorem c1848tr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245954) c1848trl c1848trr (by decide +kernel) c1848trl_closed c1848trr_closed
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261122) c1848tl c1848tr (by decide +kernel) c1848tl_closed c1848tr_closed
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 10787757217
noncomputable def c1849t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30300c3c003e00c0800c20c0f800cd0c334f030000c03030003c40c02
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1849t⟩
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849t.values = true := by
  decide +kernel
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 10851757217
noncomputable def c1850tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd47000058e351c000e4b40000e4c302000a00016380000003281000000006000558000180a3960000600002800392d
noncomputable def c1850tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30e50853000001c985c0004a1081b01a801ca0ec000420840301a8000dd2800021084030001042100c0004210403
noncomputable def c1850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805775922) c1850tl c1850tr
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x721ca128421084208821084200018000), (unpackWindows 5 3 5 0xd4351c00180028000), c1850t⟩
theorem c1850tl_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850tl.values = true := by
  decide +kernel
theorem c1850tr_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850tr.values = true := by
  decide +kernel
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805775922) c1850tl c1850tr (by decide +kernel) c1850tl_closed c1850tr_closed
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 10979757217
noncomputable def c1851tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd0ffc000f10033430f0000c030303c0c033f0
noncomputable def c1851tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f0c0f8033303ccc00c203f340c0200c08003e
noncomputable def c1851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1851tl c1851tr
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 2 3 2 0xc0), c1851t⟩
theorem c1851tl_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tl.values = true := by
  decide +kernel
theorem c1851tr_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tr.values = true := by
  decide +kernel
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1851tl c1851tr (by decide +kernel) c1851tl_closed c1851tr_closed
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 11043757217
noncomputable def c1852tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xdcc8df6db00032f7db6c0dcc8076db0003237db6c006c8df6db0e496000060000c8076db0000000006000558000180ac56000060006c8076db0
noncomputable def c1852tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca06b158def7d84c56f7bdf62b15bdef7d84c5601bdf62b15806f7d83732f7db6c131580037d8ac56000df613158def7d8
noncomputable def c1852tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 29190221232) c1852tlll c1852tllr
noncomputable def c1852tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1588defb2d356237becb4d58806fb2de56201becb40988defb2d3724000ecb4098806fb2d0562000ecb4d588003b2de562000ecb4158806fb2d
noncomputable def c1852tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2afb6e36400a8edb8d901aa3b6e364004bedb8d9e562f7becb4dca80038d90262f7becb4158bdefb2d3562f7becb40048edb8d9
noncomputable def c1852tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3940781325101) c1852tlrl c1852tlrr
noncomputable def c1852tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671103789) c1852tll c1852tlr
noncomputable def c1852trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xdc9000058e0000fb332980000ecc302000a000163b958800058e0000fb6ed940033edbb6500003b6ed940030edbb6501b83b6ed9406e3edbb65
noncomputable def c1852trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x356201d97b806e000395a026201d97b815880765ee0000fb333580033ecccd600003b333580030ecccd601b83b3335806e3ecccd6
noncomputable def c1852trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805793330) c1852trll c1852trlr
noncomputable def c1852trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1aa01d991c000007661700016ddaa6c00a80766470562f7d97b8d58bdf65ee056237d97b8d588df65ee0262f7d97b80005b76483
noncomputable def c1852trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd6ddabcc06abdf6647372af7d991c06e0076acb372a37d991c004bdf6647001237d991c00a8df664701aa37d991c00abdf6647
noncomputable def c1852trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 947711862343) c1852trrl c1852trrr
noncomputable def c1852tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40951047662) c1852trl c1852trr
noncomputable def c1852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28654287065) c1852tl c1852tr
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1f6d8edb7bec37d803b3def1bde01bc0018000), (unpackWindows 13 3 5 0xdc372a035400a9b92e5626ac41588131001200180028000), c1852t⟩
theorem c1852tlll_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tlll.values = true := by
  decide +kernel
theorem c1852tllr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tllr.values = true := by
  decide +kernel
theorem c1852tll_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 29190221232) c1852tlll c1852tllr (by decide +kernel) c1852tlll_closed c1852tllr_closed
theorem c1852tlrl_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tlrl.values = true := by
  decide +kernel
theorem c1852tlrr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tlrr.values = true := by
  decide +kernel
theorem c1852tlr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3940781325101) c1852tlrl c1852tlrr (by decide +kernel) c1852tlrl_closed c1852tlrr_closed
theorem c1852tl_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671103789) c1852tll c1852tlr (by decide +kernel) c1852tll_closed c1852tlr_closed
theorem c1852trll_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852trll.values = true := by
  decide +kernel
theorem c1852trlr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852trlr.values = true := by
  decide +kernel
theorem c1852trl_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805793330) c1852trll c1852trlr (by decide +kernel) c1852trll_closed c1852trlr_closed
theorem c1852trrl_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852trrl.values = true := by
  decide +kernel
theorem c1852trrr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852trrr.values = true := by
  decide +kernel
theorem c1852trr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 947711862343) c1852trrl c1852trrr (by decide +kernel) c1852trrl_closed c1852trrr_closed
theorem c1852tr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40951047662) c1852trl c1852trr (by decide +kernel) c1852trl_closed c1852trr_closed
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28654287065) c1852tl c1852tr (by decide +kernel) c1852tl_closed c1852tr_closed
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
