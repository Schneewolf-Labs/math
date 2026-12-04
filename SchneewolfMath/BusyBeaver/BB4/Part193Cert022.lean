import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c1956M : Machine 4 := unpackMachine4 16696223297
noncomputable def c1956tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38e165b101d8fb3ed54ec4800381d01d801c2c94003d9f65b1000f65cd8500000003281000000006018938000180000e000d8500005973281
noncomputable def c1956tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d90b2eb3ceca8e167ae01d8000123c0763ecbacf0000fb2e67800042cb99e3b120000e0800000653820000b994e08ecad9f67ae
noncomputable def c1956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31745440597) c1956tl c1956tr
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x70b59f6b2e601c2167becf8596fb2c0018000), (unpackWindows 4 3 5 0x1d876240038000), c1956t⟩
theorem c1956tl_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tl.values = true := by
  decide +kernel
theorem c1956tr_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tr.values = true := by
  decide +kernel
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31745440597) c1956tl c1956tr (by decide +kernel) c1956tl_closed c1956tr_closed
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 16699423297
noncomputable def c1957tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1f038d34f407c4634d3d01d801d349400000032813b12000e8740038e9a5b1c3e718c63430f980718d0c3e638c63400038003614000000006018938000180c3e6000e340003d34bc5c
noncomputable def c1957tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7c0e9a7af01f11a69ebcf87c6349ea3e1e01d27a8f878e349ea01d8000123c00000653820001a5dce08003c69a5e13e1e38c6934f87c631a4d3b120000e08000534bb9e
noncomputable def c1957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1067165620813) c1957tl c1957tr
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x11a6874d46341c6801d23188e3100e34d2c0018000), (unpackWindows 6 3 5 0x7c1f0f01d876240038000), c1957t⟩
theorem c1957tl_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tl.values = true := by
  decide +kernel
theorem c1957tr_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tr.values = true := by
  decide +kernel
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1067165620813) c1957tl c1957tr (by decide +kernel) c1957tl_closed c1957tr_closed
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 16645031297
noncomputable def c1958tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf30f3cc0c33330cc0cf3300f000330f030000c0c030003c300cc
noncomputable def c1958tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cb3032f0fc430cdcc33403f1c0fc430f1003c700f1cc3c4c3f1
noncomputable def c1958tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c1958tll c1958tlr
noncomputable def c1958trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffcb300e0ffcb3ff23ffcb0ff233fcbc3f2c0fc8c3f203fcbcff2
noncomputable def c1958trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fff03ffc3ce000fcc03f00f3b03cec0c38c30ef0c38c3ce
noncomputable def c1958tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c1958trl c1958trr
noncomputable def c1958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1958tl c1958tr
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1958t⟩
theorem c1958tll_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tll.values = true := by
  decide +kernel
theorem c1958tlr_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tlr.values = true := by
  decide +kernel
theorem c1958tl_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c1958tll c1958tlr (by decide +kernel) c1958tll_closed c1958tlr_closed
theorem c1958trl_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958trl.values = true := by
  decide +kernel
theorem c1958trr_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958trr.values = true := by
  decide +kernel
theorem c1958tr_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c1958trl c1958trr (by decide +kernel) c1958trl_closed c1958trr_closed
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1958tl c1958tr (by decide +kernel) c1958tl_closed c1958tr_closed
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 16648231297
noncomputable def c1959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4ccdf337ccc00c3c3033300f1
noncomputable def c1959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcf0efc3830ecfc8ff2ffcb30e
noncomputable def c1959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1959tl c1959tr
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1959t⟩
theorem c1959tl_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tl.values = true := by
  decide +kernel
theorem c1959tr_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tr.values = true := by
  decide +kernel
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1959tl c1959tr (by decide +kernel) c1959tl_closed c1959tr_closed
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 16661031297
noncomputable def c1960tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b12000e074003adef7c0000ef7bdf000000003281000e38496c0003c24b7c0000000006018938000180000e000d850003c96f7c0
noncomputable def c1960tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d8000123c0002df03820000f7c0e0807600709263b120000e080000065382000125be0740002def81d0000f7be0740004970382
noncomputable def c1960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69515293) c1960tl c1960tr
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1c2401c1ef7adef92df092c0018000), (unpackWindows 4 3 5 0x1d876240038000), c1960t⟩
theorem c1960tl_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tl.values = true := by
  decide +kernel
theorem c1960tr_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tr.values = true := by
  decide +kernel
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69515293) c1960tl c1960tr (by decide +kernel) c1960tl_closed c1960tr_closed
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 16667431297
noncomputable def c1961tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xec4800381d0000f7be0740758070ad8000f5855f00003c2b0ac80000000ca04003d5ef7c0000f0abdf000038003614000000006018938000180000ef7bdf000038e157c0
noncomputable def c1961tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38e165b201d8000123c00042b091e00010ac0e08000561238201d801c2c9800000653820000f7c0e080038e1582d00010abe074000561581d3b120000e0800055f0382
noncomputable def c1961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90109981) c1961tl c1961tr
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x56151c2b0ac003842afabdef7bc0018000), (unpackWindows 4 3 5 0x1d876240038000), c1961t⟩
theorem c1961tl_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tl.values = true := by
  decide +kernel
theorem c1961tr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tr.values = true := by
  decide +kernel
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90109981) c1961tl c1961tr (by decide +kernel) c1961tl_closed c1961tr_closed
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 16677031297
noncomputable def c1962tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cd0c33730cd0c3333ff03ffc000f13cfc033f0ccfc030f0000c0f030cc3c03ff0
noncomputable def c1962tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cf8c03f30cf803f200cf80f3e0fccb303203cc83fcd03f34cfcdcff373f32
noncomputable def c1962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1962tl c1962tr
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1962t⟩
theorem c1962tl_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962tl.values = true := by
  decide +kernel
theorem c1962tr_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962tr.values = true := by
  decide +kernel
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1962tl c1962tr (by decide +kernel) c1962tl_closed c1962tr_closed
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 16680231297
noncomputable def c1963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c83f2f3c4ccdf3340f1c3c4ccc00c3c30f330cf1
noncomputable def c1963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec0fc3fecff8ffeccf8f3e3fcbff20cfbf3e
noncomputable def c1963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1963tl c1963tr
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1963t⟩
theorem c1963tl_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tl.values = true := by
  decide +kernel
theorem c1963tr_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tr.values = true := by
  decide +kernel
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1963tl c1963tr (by decide +kernel) c1963tl_closed c1963tr_closed
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 16693031297
noncomputable def c1964tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b12000e074003adef7c0000ef7bdf000000003281000e384d6c0003c26b7c0000000006018938000180000e000d850003cd6f7c0
noncomputable def c1964tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d8000123c0002df03820000f7c0e0807600709a63b120000e080000065382000135be0740002def81d0000f7be0740004d70382
noncomputable def c1964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69646365) c1964tl c1964tr
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1c2601c1ef7adef9adf09ac0018000), (unpackWindows 4 3 5 0x1d876240038000), c1964t⟩
theorem c1964tl_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964tl.values = true := by
  decide +kernel
theorem c1964tr_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964tr.values = true := by
  decide +kernel
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69646365) c1964tl c1964tr (by decide +kernel) c1964tl_closed c1964tr_closed
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 16705839297
noncomputable def c1965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3233cb0f13337ccd3333ccc00c3c30f0300f1
noncomputable def c1965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3fffcb0030fcb3f23fcb03f
noncomputable def c1965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1965tl c1965tr
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1965t⟩
theorem c1965tl_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965tl.values = true := by
  decide +kernel
theorem c1965tr_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965tr.values = true := by
  decide +kernel
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1965tl c1965tr (by decide +kernel) c1965tl_closed c1965tr_closed
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 16769839297
noncomputable def c1966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3203c8ccd03c70f1f334cccf330c0c00c3c30f030031
noncomputable def c1966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3fc0fc33fccfcff2ffc83f233cbcf2cfcb003
noncomputable def c1966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1966tl c1966tr
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1966t⟩
theorem c1966tl_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tl.values = true := by
  decide +kernel
theorem c1966tr_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tr.values = true := by
  decide +kernel
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1966tl c1966tr (by decide +kernel) c1966tl_closed c1966tr_closed
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 16833839297
noncomputable def c1967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c803230c8ccd03370cdf3340f13333ccc303003030c3c30f0330f1
noncomputable def c1967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cff03f3c0ff030cfc303ffcb003cfc8cf2f3c83f23fcb303
noncomputable def c1967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1967tl c1967tr
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1967t⟩
theorem c1967tl_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967tl.values = true := by
  decide +kernel
theorem c1967tr_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967tr.values = true := by
  decide +kernel
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1967tl c1967tr (by decide +kernel) c1967tl_closed c1967tr_closed
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 16897839297
noncomputable def c1968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3233cb0f13337ccd3333ccc00c3c30f0300f1
noncomputable def c1968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcff03f0cff33fffc80030fcb3f23fcb003
noncomputable def c1968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1968tl c1968tr
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1968t⟩
theorem c1968tl_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tl.values = true := by
  decide +kernel
theorem c1968tr_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tr.values = true := by
  decide +kernel
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1968tl c1968tr (by decide +kernel) c1968tl_closed c1968tr_closed
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 17025839297
noncomputable def c1969t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33f300fc033f00fc830f2cc3cbc003cc33400f10c334f00c000c0f0300c3333032
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3300), c1969t⟩
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969t.values = true := by
  decide +kernel
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 17153839297
noncomputable def c1970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cb0f13337ccd3333ccc00c3c30f0300f1
noncomputable def c1970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcff03f0cff33f3fcbff2f3c83f2cfcb003
noncomputable def c1970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1970tl c1970tr
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1970t⟩
theorem c1970tl_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tl.values = true := by
  decide +kernel
theorem c1970tr_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tr.values = true := by
  decide +kernel
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1970tl c1970tr (by decide +kernel) c1970tl_closed c1970tr_closed
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 17217839297
noncomputable def c1971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c83f2f0cbccd30c8cf2c3c7ccc03c7c0c00c3c303330ccd
noncomputable def c1971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33f30ffc3fccffc0300ff0033fcbff2300f03f
noncomputable def c1971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1971tl c1971tr
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1971t⟩
theorem c1971tl_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971tl.values = true := by
  decide +kernel
theorem c1971tr_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971tr.values = true := by
  decide +kernel
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1971tl c1971tr (by decide +kernel) c1971tl_closed c1971tr_closed
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 17345839297
noncomputable def c1972tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c430cc3c333f0cc3c3c3f0f0000c330303c0c0f00c
noncomputable def c1972tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3cbf3cdcc0c830f20cf3733cdf033430cdcc334f3cd
noncomputable def c1972tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1972tll c1972tlr
noncomputable def c1972trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300ff33333cccff333fcfcbc0330cfcb33f23cfc83333
noncomputable def c1972trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcfc3f3fcfcfcff3f03cfccf3f00cfcc33ff0cffcf3f
noncomputable def c1972tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245823) c1972trl c1972trr
noncomputable def c1972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1972tl c1972tr
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1972t⟩
theorem c1972tll_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tll.values = true := by
  decide +kernel
theorem c1972tlr_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tlr.values = true := by
  decide +kernel
theorem c1972tl_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1972tll c1972tlr (by decide +kernel) c1972tll_closed c1972tlr_closed
theorem c1972trl_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972trl.values = true := by
  decide +kernel
theorem c1972trr_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972trr.values = true := by
  decide +kernel
theorem c1972tr_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245823) c1972trl c1972trr (by decide +kernel) c1972trl_closed c1972trr_closed
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1972tl c1972tr (by decide +kernel) c1972tl_closed c1972tr_closed
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 17473839297
noncomputable def c1973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3233cb0f13337ccd3333ccc00c3c30f0300f1
noncomputable def c1973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3fffcb0330fcb3f23fcb03f
noncomputable def c1973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1973tl c1973tr
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1973t⟩
theorem c1973tl_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tl.values = true := by
  decide +kernel
theorem c1973tr_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tr.values = true := by
  decide +kernel
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1973tl c1973tr (by decide +kernel) c1973tl_closed c1973tr_closed
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 17537839297
noncomputable def c1974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf23337ccd30cbccc03c7c0c00c3c3033330f1
noncomputable def c1974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcff03f0cff33fc0ccc33cfc8ff2ffcbc33
noncomputable def c1974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1974tl c1974tr
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1974t⟩
theorem c1974tl_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974tl.values = true := by
  decide +kernel
theorem c1974tr_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974tr.values = true := by
  decide +kernel
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1974tl c1974tr (by decide +kernel) c1974tl_closed c1974tr_closed
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 17665839297
noncomputable def c1975tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330320c3c833cd0c33730cdccf3430cc3c330f0f0000c0f0303c03000f1
noncomputable def c1975tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cffcf3f30cffc33f03cfcc03ff00ff33f200fc833f2f00cc033f
noncomputable def c1975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1975tl c1975tr
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1975t⟩
theorem c1975tl_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975tl.values = true := by
  decide +kernel
theorem c1975tr_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975tr.values = true := by
  decide +kernel
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1975tl c1975tr (by decide +kernel) c1975tl_closed c1975tr_closed
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 17793839297
noncomputable def c1976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3233cb0f13337ccd3333ccc00c3c30f0300f1
noncomputable def c1976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3fffcb0330fcb3f23fcb03f
noncomputable def c1976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1976tl c1976tr
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1976t⟩
theorem c1976tl_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976tl.values = true := by
  decide +kernel
theorem c1976tr_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976tr.values = true := by
  decide +kernel
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1976tl c1976tr (by decide +kernel) c1976tl_closed c1976tr_closed
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 16705855297
noncomputable def c1977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffff2c00f3f230c83f23fc8cfd03c70f13330030f0c3c0cf333cfd
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1977t⟩
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977t.values = true := by
  decide +kernel
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 16769855297
noncomputable def c1978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f403103c70f1f030ccc00c3c303033ccc
noncomputable def c1978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcbff2c00c3f230c80f2c3cb3f2
noncomputable def c1978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1978tl c1978tr
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1978t⟩
theorem c1978tl_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tl.values = true := by
  decide +kernel
theorem c1978tr_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tr.values = true := by
  decide +kernel
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1978tl c1978tr (by decide +kernel) c1978tl_closed c1978tr_closed
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 16833855297
noncomputable def c1979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7ccc03c70f13033c0c00c0c30f0c0ccc
noncomputable def c1979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcff2ffcb00330c83f233f7cfd00cb3f2
noncomputable def c1979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1979tl c1979tr
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1979t⟩
theorem c1979tl_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tl.values = true := by
  decide +kernel
theorem c1979tr_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tr.values = true := by
  decide +kernel
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1979tl c1979tr (by decide +kernel) c1979tl_closed c1979tr_closed
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 16897855297
noncomputable def c1980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1c3c4ccc00c3c30f033ccc
noncomputable def c1980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc003c00cff230c83f2cfcbff2
noncomputable def c1980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1980tl c1980tr
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1980t⟩
theorem c1980tl_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980tl.values = true := by
  decide +kernel
theorem c1980tr_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980tr.values = true := by
  decide +kernel
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1980tl c1980tr (by decide +kernel) c1980tl_closed c1980tr_closed
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 17025855297
noncomputable def c1981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7ccc03c70f13033c0c00c0c30f0c0ccc
noncomputable def c1981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcbff2c00c3f233f7cfd30cb3f2
noncomputable def c1981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1981tl c1981tr
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1981t⟩
theorem c1981tl_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981tl.values = true := by
  decide +kernel
theorem c1981tr_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981tr.values = true := by
  decide +kernel
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1981tl c1981tr (by decide +kernel) c1981tl_closed c1981tr_closed
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 17153855297
noncomputable def c1982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1c3c4ccc00c3c30f033ccc
noncomputable def c1982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffff2c00f3f230cbc320fc8ff2
noncomputable def c1982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1982tl c1982tr
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1982t⟩
theorem c1982tl_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982tl.values = true := by
  decide +kernel
theorem c1982tr_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982tr.values = true := by
  decide +kernel
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1982tl c1982tr (by decide +kernel) c1982tl_closed c1982tr_closed
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 17217855297
noncomputable def c1983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cb0f133f7cfd3333ccc00c3c30f0300f1
noncomputable def c1983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc03fc0fcc3fc00cc03cfc8ff2ffcbc03
noncomputable def c1983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1983tl c1983tr
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1983t⟩
theorem c1983tl_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tl.values = true := by
  decide +kernel
theorem c1983tr_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tr.values = true := by
  decide +kernel
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1983tl c1983tr (by decide +kernel) c1983tl_closed c1983tr_closed
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 17345855297
noncomputable def c1984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7ccc03c70f13033c0c00c0c30f0c0ccc
noncomputable def c1984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcbff2c0cc3f233f7cfd30cb3f2
noncomputable def c1984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1984tl c1984tr
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1984t⟩
theorem c1984tl_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tl.values = true := by
  decide +kernel
theorem c1984tr_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tr.values = true := by
  decide +kernel
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1984tl c1984tr (by decide +kernel) c1984tl_closed c1984tr_closed
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 17473855297
noncomputable def c1985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffff2c0cf3f230c83f23fc8cfd03c70f13330030f0c3c0cf333cfd
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1985t⟩
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985t.values = true := by
  decide +kernel
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 17537855297
noncomputable def c1986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4ccc00c3c30f033ccc
noncomputable def c1986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc33f0cfff20fcb3f23fcb033
noncomputable def c1986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1986tl c1986tr
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1986t⟩
theorem c1986tl_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986tl.values = true := by
  decide +kernel
theorem c1986tr_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986tr.values = true := by
  decide +kernel
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1986tl c1986tr (by decide +kernel) c1986tl_closed c1986tr_closed
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 17665855297
noncomputable def c1987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ccc03c70f1f3c3c0c00c3c3033c0ccc
noncomputable def c1987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcff2ffcb03330c83f2cff4ffdfff73f2
noncomputable def c1987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1987tl c1987tr
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1987t⟩
theorem c1987tl_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tl.values = true := by
  decide +kernel
theorem c1987tr_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tr.values = true := by
  decide +kernel
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1987tl c1987tr (by decide +kernel) c1987tl_closed c1987tr_closed
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 17793855297
noncomputable def c1988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4ccc00c3c30f033ccc
noncomputable def c1988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffff2c0cf3f233cbcf20fc8ff2
noncomputable def c1988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1988tl c1988tr
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1988t⟩
theorem c1988tl_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tl.values = true := by
  decide +kernel
theorem c1988tr_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tr.values = true := by
  decide +kernel
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1988tl c1988tr (by decide +kernel) c1988tl_closed c1988tr_closed
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 16648263297
noncomputable def c1989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303df0f40f1c3c403df330c3100c3c303333c31
noncomputable def c1989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccec0fc0cec338ccecfc8ff2f3f4c320fcbff2
noncomputable def c1989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1989tl c1989tr
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1989t⟩
theorem c1989tl_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989tl.values = true := by
  decide +kernel
theorem c1989tr_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989tr.values = true := by
  decide +kernel
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1989tl c1989tr (by decide +kernel) c1989tl_closed c1989tr_closed
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 16651463297
noncomputable def c1990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc3c4c3df0f7cccf0c7c3000c0c3033300f1
noncomputable def c1990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccec0ffff2c038cce0fcb3f2f3f403230c8ff2
noncomputable def c1990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1990tl c1990tr
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1990t⟩
theorem c1990tl_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tl.values = true := by
  decide +kernel
theorem c1990tr_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tr.values = true := by
  decide +kernel
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1990tl c1990tr (by decide +kernel) c1990tl_closed c1990tr_closed
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 16654663297
noncomputable def c1991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c70f1f0f7ccc00c3c303333c31
noncomputable def c1991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcccef338ff230c83f2cfcbff2
noncomputable def c1991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1991tl c1991tr
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1991t⟩
theorem c1991tl_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991tl.values = true := by
  decide +kernel
theorem c1991tr_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991tr.values = true := by
  decide +kernel
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1991tl c1991tr (by decide +kernel) c1991tl_closed c1991tr_closed
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 16667463297
noncomputable def c1992tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca05cb9800048d01da5842fa0076e610be85cd20000a04003e730bc0000e5842f40003800371400000000601cb38000180000f0cc2f00003e610bd0
noncomputable def c1992tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4d39867304134c339cc104d39cc3304f34e730cc104d25867304f3480b0cc104d30cc3304003c2179b50001085e674000661799d04d202c3304f34c330cc1
noncomputable def c1992tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023678626205) c1992tll c1992tlr
noncomputable def c1992trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x19842879cb9800582600000194e08000661038200010850e08009c3304dd00279cc1374009e6104dd0026584137407996104dd01e79841374ee58000382
noncomputable def c1992trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x19cc2138077000058f3b9602c2138000433084e000f0cc2138009e73982601dc58434b8079e61982601e65866098009e61982600270ce6098003c21a6ba
noncomputable def c1992tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2573309990) c1992trl c1992trr
noncomputable def c1992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82920578241) c1992tl c1992tr
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xce730ce730c9619ce610cc33081610016000140018000), (unpackWindows 7 3 5 0xe5cc079801301dc772c0038000), c1992t⟩
theorem c1992tll_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992tll.values = true := by
  decide +kernel
theorem c1992tlr_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992tlr.values = true := by
  decide +kernel
theorem c1992tl_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023678626205) c1992tll c1992tlr (by decide +kernel) c1992tll_closed c1992tlr_closed
theorem c1992trl_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992trl.values = true := by
  decide +kernel
theorem c1992trr_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992trr.values = true := by
  decide +kernel
theorem c1992tr_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2573309990) c1992trl c1992trr (by decide +kernel) c1992trl_closed c1992trr_closed
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82920578241) c1992tl c1992tr (by decide +kernel) c1992tl_closed c1992tr_closed
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 16680263297
noncomputable def c1993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c70f1f0f7ccc00c3c303333c31
noncomputable def c1993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccfef3f8ff230c83f2cfcbff2
noncomputable def c1993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1993tl c1993tr
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1993t⟩
theorem c1993tl_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tl.values = true := by
  decide +kernel
theorem c1993tr_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tr.values = true := by
  decide +kernel
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1993tl c1993tr (by decide +kernel) c1993tl_closed c1993tr_closed
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 16683463297
noncomputable def c1994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f70f1f0f4cfdf333c3100c3c3033300f1
noncomputable def c1994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff0f8cfef3f8ff2f0c83f2cfcbff2
noncomputable def c1994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1994tl c1994tr
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1994t⟩
theorem c1994tl_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994tl.values = true := by
  decide +kernel
theorem c1994tr_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994tr.values = true := by
  decide +kernel
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1994tl c1994tr (by decide +kernel) c1994tl_closed c1994tr_closed
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 16686663297
noncomputable def c1995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f70f1f0f4cfdf333c3100c3c3033300f1
noncomputable def c1995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfec0fcff2f0c83f2cfcbff2
noncomputable def c1995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1995tl c1995tr
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1995t⟩
theorem c1995tl_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tl.values = true := by
  decide +kernel
theorem c1995tr_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tr.values = true := by
  decide +kernel
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1995tl c1995tr (by decide +kernel) c1995tl_closed c1995tr_closed
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 16693063297
noncomputable def c1996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c7c3df0c4fccff300f10f30cccf3300cc00c3c30c3333cc
noncomputable def c1996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03f33fbcfec0fcff2ffc83f2f3f4c32cfc8c3e
noncomputable def c1996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1996tl c1996tr
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1996t⟩
theorem c1996tl_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996tl.values = true := by
  decide +kernel
theorem c1996tr_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996tr.values = true := by
  decide +kernel
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1996tl c1996tr (by decide +kernel) c1996tl_closed c1996tr_closed
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 16696263297
noncomputable def c1997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff70f1f0f4cfdf333c3100c3c3033300f1
noncomputable def c1997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffff233fbcfe0fcb3f23ff7ffd30c8ff2
noncomputable def c1997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1997tl c1997tr
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1997t⟩
theorem c1997tl_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997tl.values = true := by
  decide +kernel
theorem c1997tr_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997tr.values = true := by
  decide +kernel
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1997tl c1997tr (by decide +kernel) c1997tl_closed c1997tr_closed
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
noncomputable def c1998M : Machine 4 := unpackMachine4 16699463297
noncomputable def c1998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c83f233f70f1f0f7cfdf0c4fccff30ccc00c3c30f3300f1
noncomputable def c1998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3fffffb3fe3ffb03ff3fb0fe33f8c3e3fcbff203f83fe
noncomputable def c1998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1998tl c1998tr
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1998t⟩
theorem c1998tl_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998tl.values = true := by
  decide +kernel
theorem c1998tr_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998tr.values = true := by
  decide +kernel
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1998tl c1998tr (by decide +kernel) c1998tl_closed c1998tr_closed
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 16702663297
noncomputable def c1999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd30cb0f1f0f4cfdf333c3100c3c3033300f1
noncomputable def c1999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfff33fbcfecfc8ff2ffcb03f
noncomputable def c1999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1999tl c1999tr
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1999t⟩
theorem c1999tl_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999tl.values = true := by
  decide +kernel
theorem c1999tr_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999tr.values = true := by
  decide +kernel
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1999tl c1999tr (by decide +kernel) c1999tl_closed c1999tr_closed
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 16645071297
noncomputable def c2000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c4cfd03c70f133c70cc3333c3000c30300333ccc
noncomputable def c2000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03fcf38fceff3bff2f03b3f230c83f23fc83ce
noncomputable def c2000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2000tl c2000tr
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2000t⟩
theorem c2000tl_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000tl.values = true := by
  decide +kernel
theorem c2000tr_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000tr.values = true := by
  decide +kernel
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2000tl c2000tr (by decide +kernel) c2000tl_closed c2000tr_closed
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 16651471297
noncomputable def c2001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70f103f70fd3333ccc00c0c30f0c00f1
noncomputable def c2001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fffc8c0ef03b3f2c0c8c320fc8ff2
noncomputable def c2001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2001tl c2001tr
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2001t⟩
theorem c2001tl_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001tl.values = true := by
  decide +kernel
theorem c2001tr_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001tr.values = true := by
  decide +kernel
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2001tl c2001tr (by decide +kernel) c2001tl_closed c2001tr_closed
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 16664271297
noncomputable def c2002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c4c3df0f7ccc00c3c3033300f1
noncomputable def c2002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffff2f03b3f230cbc320fc8ff2
noncomputable def c2002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2002tl c2002tr
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2002t⟩
theorem c2002tl_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002tl.values = true := by
  decide +kernel
theorem c2002tr_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002tr.values = true := by
  decide +kernel
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2002tl c2002tr (by decide +kernel) c2002tl_closed c2002tr_closed
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 16667471297
noncomputable def c2003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f403203f70fd33f7ccc03c7c3000c0c3033330f1
noncomputable def c2003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec0fc00ec038c0ecfc8ff230cbc320fcbff2
noncomputable def c2003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2003tl c2003tr
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2003t⟩
theorem c2003tl_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003tl.values = true := by
  decide +kernel
theorem c2003tr_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003tr.values = true := by
  decide +kernel
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2003tl c2003tr (by decide +kernel) c2003tl_closed c2003tr_closed
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 16670671297
noncomputable def c2004tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4cfdf3f7ccc00c3c3033300f1
noncomputable def c2004tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff03f30ffff20fcb3f23fcbc0e
noncomputable def c2004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2004tl c2004tr
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2004t⟩
theorem c2004tl_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004tl.values = true := by
  decide +kernel
theorem c2004tr_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004tr.values = true := by
  decide +kernel
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2004tl c2004tr (by decide +kernel) c2004tl_closed c2004tr_closed
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 16677071297
noncomputable def c2005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fffcbc3ecfc8c320fc8ff233f40f1c3c4ccc00c3c30f333cfd
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2005t⟩
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005t.values = true := by
  decide +kernel
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 16680271297
noncomputable def c2006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f70f1f0f4cfdf333c3100c3c3033300f1
noncomputable def c2006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff0f8cfef3f8ff2f0c83f2cfcbff2
noncomputable def c2006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2006tl c2006tr
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2006t⟩
theorem c2006tl_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tl.values = true := by
  decide +kernel
theorem c2006tr_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tr.values = true := by
  decide +kernel
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2006tl c2006tr (by decide +kernel) c2006tl_closed c2006tr_closed
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 16683471297
noncomputable def c2007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffff2f0fb3f2f0c83f23fcbcfdc3c4cfdf330030f0c0ccc03c4c32
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2007t⟩
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007t.values = true := by
  decide +kernel
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 16693071297
noncomputable def c2008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fffcbc3ecfc8c320fc8ff233f40f1c3c4ccc00c3c30f333cfd
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2008t⟩
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008t.values = true := by
  decide +kernel
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 16696271297
noncomputable def c2009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fffcbc3ecfc8c320fc8ff233f40f1c3c4ccc00c3c30f333cfd
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2009t⟩
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009t.values = true := by
  decide +kernel
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 16699471297
noncomputable def c2010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc8ff230c8cfdf3f43f203c4fccff30ccc00c3c30f3330f1
noncomputable def c2010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfffffecff8ffec0fccfef3f80fe30fbc3ec3f83fe
noncomputable def c2010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2010tl c2010tr
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2010t⟩
theorem c2010tl_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tl.values = true := by
  decide +kernel
theorem c2010tr_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tr.values = true := by
  decide +kernel
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2010tl c2010tr (by decide +kernel) c2010tl_closed c2010tr_closed
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 16702671297
noncomputable def c2011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f7ccc00c3c3033300f1
noncomputable def c2011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff03f33ffff20fcb3f23fcbc3e
noncomputable def c2011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2011tl c2011tr
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2011t⟩
theorem c2011tl_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tl.values = true := by
  decide +kernel
theorem c2011tr_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tr.values = true := by
  decide +kernel
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2011tl c2011tr (by decide +kernel) c2011tl_closed c2011tr_closed
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 16641879297
noncomputable def c2012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffff2c0ff3f2f0c83f23fcbcfdc3c4cfdf330030f0c0ccc03c4c32
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2012t⟩
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012t.values = true := by
  decide +kernel
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 16645095297
noncomputable def c2013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1c3c4cf1ff333cc3f300f1f3330cc3333c3000c303003303cc
noncomputable def c2013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0fc0ffff3b3ce3f3803f3038ff2ffc83f2f3f4c32cfc83ce
noncomputable def c2013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2013tl c2013tr
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2013t⟩
theorem c2013tl_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tl.values = true := by
  decide +kernel
theorem c2013tr_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tr.values = true := by
  decide +kernel
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2013tl c2013tr (by decide +kernel) c2013tl_closed c2013tr_closed
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 16651495297
noncomputable def c2014tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf30fcc3333ccc0f333f03fc3c3000c0c300fc3ff0
noncomputable def c2014tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff40fdc3f4cfdcfc4ff103c70f10fc7ff1
noncomputable def c2014tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2014tll c2014tlr
noncomputable def c2014trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c0e3fcbff20038c320fc80323ff7ffdc0cb3f2
noncomputable def c2014trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ffcf38fcec338cce0f3bfce
noncomputable def c2014tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2014trl c2014trr
noncomputable def c2014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2014tl c2014tr
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2014t⟩
theorem c2014tll_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tll.values = true := by
  decide +kernel
theorem c2014tlr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tlr.values = true := by
  decide +kernel
theorem c2014tl_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2014tll c2014tlr (by decide +kernel) c2014tll_closed c2014tlr_closed
theorem c2014trl_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014trl.values = true := by
  decide +kernel
theorem c2014trr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014trr.values = true := by
  decide +kernel
theorem c2014tr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2014trl c2014trr (by decide +kernel) c2014trl_closed c2014trr_closed
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2014tl c2014tr (by decide +kernel) c2014tl_closed c2014tr_closed
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
noncomputable def c2015M : Machine 4 := unpackMachine4 16667495297
noncomputable def c2015tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c1e00237e0007b648df800012de6c700780079e2c000e8de5b000038003814000edc8e05000065b9180000000006020b3800018000008de4600003ef23814
noncomputable def c2015tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3b65bcbd000fb96f2f40006f2dc9d01e0046f2f4000491bcbd0000dc8ca040006f2328101df96cb7e0077a372df80000000ca04f058003c9d
noncomputable def c2015tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128907768) c2015tll c2015tlr
noncomputable def c2015trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb6e48f5600012479f68003ee5e7c23c380023d5800b3648f5601e196cbcb80782372f2e00000194e080006465382872a0001038003b65e7c2
noncomputable def c2015trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb365bae7002db96eb9c07865b958f01e08de563cf0e0003ae705aa8dc91b8078011e7f23c16046e598f05c91b96605ab96c91b8078000058f
noncomputable def c2015tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032385124710) c2015trl c2015trr
noncomputable def c2015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032268546946) c2015tl c2015tr
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xdcb6d96e48d811b46f396e51b965b2de5bb921b240008de46dc8c0018000), (unpackWindows 6 3 5 0xf0e001601e0782c0038000), c2015t⟩
theorem c2015tll_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015tll.values = true := by
  decide +kernel
theorem c2015tlr_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015tlr.values = true := by
  decide +kernel
theorem c2015tl_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128907768) c2015tll c2015tlr (by decide +kernel) c2015tll_closed c2015tlr_closed
theorem c2015trl_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015trl.values = true := by
  decide +kernel
theorem c2015trr_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015trr.values = true := by
  decide +kernel
theorem c2015tr_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032385124710) c2015trl c2015trr (by decide +kernel) c2015trl_closed c2015trr_closed
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032268546946) c2015tl c2015tr (by decide +kernel) c2015tl_closed c2015tr_closed
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 16670695297
noncomputable def c2016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133f4fccff300f1f3303cc00c3c3033333cc
noncomputable def c2016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ff3fcbff230c83f2cfc8c0e
noncomputable def c2016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2016tl c2016tr
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2016t⟩
theorem c2016tl_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tl.values = true := by
  decide +kernel
theorem c2016tr_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tr.values = true := by
  decide +kernel
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2016tl c2016tr (by decide +kernel) c2016tl_closed c2016tr_closed
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 16677095297
noncomputable def c2017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4fccff300f1f3303cc00c3c3033333cc
noncomputable def c2017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc3ec0fc0ffcfc8ff2f3f4c320fcbff2
noncomputable def c2017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2017tl c2017tr
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2017t⟩
theorem c2017tl_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tl.values = true := by
  decide +kernel
theorem c2017tr_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tr.values = true := by
  decide +kernel
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2017tl c2017tr (by decide +kernel) c2017tl_closed c2017tr_closed
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
noncomputable def c2018M : Machine 4 := unpackMachine4 16680295297
noncomputable def c2018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c7c3dff33c3103c43cccf30ccc00c3c30f330fcc
noncomputable def c2018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff33fbcfec0fcff2ffc83f2f3f4c32cfc8c3e
noncomputable def c2018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2018tl c2018tr
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2018t⟩
theorem c2018tl_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tl.values = true := by
  decide +kernel
theorem c2018tr_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tr.values = true := by
  decide +kernel
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2018tl c2018tr (by decide +kernel) c2018tl_closed c2018tr_closed
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
noncomputable def c2019M : Machine 4 := unpackMachine4 16683495297
noncomputable def c2019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133f4fccff300f1f3303cc00c3c3033333cc
noncomputable def c2019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc3ec0fc0ffcfc8ff230cbc320fcbff2
noncomputable def c2019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2019tl c2019tr
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2019t⟩
theorem c2019tl_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tl.values = true := by
  decide +kernel
theorem c2019tr_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tr.values = true := by
  decide +kernel
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2019tl c2019tr (by decide +kernel) c2019tl_closed c2019tr_closed
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 16693095297
noncomputable def c2020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1cf30fccff30cccf3300cc00c3c30c3303cc
noncomputable def c2020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcc3e00ff03fcfc8ff2f3f4c320fcbff2
noncomputable def c2020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2020tl c2020tr
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2020t⟩
theorem c2020tl_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tl.values = true := by
  decide +kernel
theorem c2020tr_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tr.values = true := by
  decide +kernel
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2020tl c2020tr (by decide +kernel) c2020tl_closed c2020tr_closed
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 16696295297
noncomputable def c2021tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf30cccf3303cccfc0ff000c3c300fc3ff0
noncomputable def c2021tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ff103f70fd0fc73f1ff300f1c3c4ff1
noncomputable def c2021tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2021tll c2021tlr
noncomputable def c2021trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fb3f23fcbff2fff4c320ff73fd3ff43f2
noncomputable def c2021trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fffffe0ffb3fe3ffb03f
noncomputable def c2021tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2021trl c2021trr
noncomputable def c2021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2021tl c2021tr
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2021t⟩
theorem c2021tll_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tll.values = true := by
  decide +kernel
theorem c2021tlr_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tlr.values = true := by
  decide +kernel
theorem c2021tl_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2021tll c2021tlr (by decide +kernel) c2021tll_closed c2021tlr_closed
theorem c2021trl_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021trl.values = true := by
  decide +kernel
theorem c2021trr_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021trr.values = true := by
  decide +kernel
theorem c2021tr_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2021trl c2021trr (by decide +kernel) c2021trl_closed c2021trr_closed
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2021tl c2021tr (by decide +kernel) c2021tl_closed c2021tr_closed
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 16699495297
noncomputable def c2022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133f4fccff300f1f3303cc00c3c3033333cc
noncomputable def c2022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc0fec3fb03f3fcbff230c83f2cfc8c3e
noncomputable def c2022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2022tl c2022tr
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2022t⟩
theorem c2022tl_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tl.values = true := by
  decide +kernel
theorem c2022tr_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tr.values = true := by
  decide +kernel
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2022tl c2022tr (by decide +kernel) c2022tl_closed c2022tr_closed
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 16702695297
noncomputable def c2023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4fccff300f1f3303cc00c3c3033333cc
noncomputable def c2023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc3ec0fc0ffcfc8ff2f3f4c320fcbff2
noncomputable def c2023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2023tl c2023tr
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2023t⟩
theorem c2023tl_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tl.values = true := by
  decide +kernel
theorem c2023tr_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tr.values = true := by
  decide +kernel
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2023tl c2023tr (by decide +kernel) c2023tl_closed c2023tr_closed
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 16651503297
noncomputable def c2024tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7fcc03c70f13333ccc00c0c30f0c0fcc
noncomputable def c2024tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff70fd3fc7ff103f4cfd
noncomputable def c2024tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2024tll c2024tlr
noncomputable def c2024trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303bff2003b00e0fcb3f200cb03230c8ff2
noncomputable def c2024trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffff3b03fc3ff3cec338cce0f38fce
noncomputable def c2024tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2024trl c2024trr
noncomputable def c2024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2024tl c2024tr
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2024t⟩
theorem c2024tll_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tll.values = true := by
  decide +kernel
theorem c2024tlr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tlr.values = true := by
  decide +kernel
theorem c2024tl_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2024tll c2024tlr (by decide +kernel) c2024tll_closed c2024tlr_closed
theorem c2024trl_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024trl.values = true := by
  decide +kernel
theorem c2024trr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024trr.values = true := by
  decide +kernel
theorem c2024tr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2024trl c2024trr (by decide +kernel) c2024trl_closed c2024trr_closed
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2024tl c2024tr (by decide +kernel) c2024tl_closed c2024tr_closed
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 16667503297
noncomputable def c2025tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf7eb7780003b777814000f2dde050003eef7814000000006020b38000180000e000e050003a377814
noncomputable def c2025tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca04077b772df801df2dcb7e0077ee48df801ded4237e0077c908df801dfd6a37e0077a372df8
noncomputable def c2025tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32112676344) c2025tlll c2025tllr
noncomputable def c2025tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xed46eef40780077ead000e846eef40004b77b9d0000dddca04f058003b9d00008ddee7400075bbb9d
noncomputable def c2025tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x17eb70780006ee53820001d6e0e080000065382000fb96eef40038efd6c13c160000e080005ee5382
noncomputable def c2025tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1016183741) c2025tlrl c2025tlrr
noncomputable def c2025tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 116355713) c2025tll c2025tlr
noncomputable def c2025trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e1b923d580784908f5601e1d6a3d580782108f56000ed479f08003c91e7c2000fb979f080783508f56
noncomputable def c2025trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c2a84211b8f0af5bb95e3c2bb96e578f0ab51b95e01e0ddcbd580784b72f563c2a846e578f0ac91b95e
noncomputable def c2025trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32249425750) c2025trll c2025trlr
noncomputable def c2025trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1e1b96eb7c078491badf01e1d6eeb7c078211badf01e0dddeb7c0784b77adf01e0d46eb7c078000058f3c2addc91b8f0acb7246e3c2b7eb51b8f0ac90846e3c2bd6a11b8f0aee4846e3c2a8dc91b80782377adf
noncomputable def c2025tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1033666331758) c2025trl c2025trr
noncomputable def c2025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 974251970) c2025tl c2025tr
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 22 3 5 0x77eee5beb77246da8da11b96eedddd1bbeef700ef2dc9bb92372bf5bb923ad449086a1084200018000), (unpackWindows 4 3 5 0x1e0782c0038000), c2025t⟩
theorem c2025tlll_closed : every (GhostNGram.checkLocal c2025M c2025S 2) c2025tlll.values = true := by
  decide +kernel
theorem c2025tllr_closed : every (GhostNGram.checkLocal c2025M c2025S 2) c2025tllr.values = true := by
  decide +kernel
theorem c2025tll_closed : every (GhostNGram.checkLocal c2025M c2025S 2) c2025tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32112676344) c2025tlll c2025tllr (by decide +kernel) c2025tlll_closed c2025tllr_closed
theorem c2025tlrl_closed : every (GhostNGram.checkLocal c2025M c2025S 2) c2025tlrl.values = true := by
  decide +kernel
theorem c2025tlrr_closed : every (GhostNGram.checkLocal c2025M c2025S 2) c2025tlrr.values = true := by
  decide +kernel
theorem c2025tlr_closed : every (GhostNGram.checkLocal c2025M c2025S 2) c2025tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1016183741) c2025tlrl c2025tlrr (by decide +kernel) c2025tlrl_closed c2025tlrr_closed
theorem c2025tl_closed : every (GhostNGram.checkLocal c2025M c2025S 2) c2025tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 116355713) c2025tll c2025tlr (by decide +kernel) c2025tll_closed c2025tlr_closed
theorem c2025trll_closed : every (GhostNGram.checkLocal c2025M c2025S 2) c2025trll.values = true := by
  decide +kernel
theorem c2025trlr_closed : every (GhostNGram.checkLocal c2025M c2025S 2) c2025trlr.values = true := by
  decide +kernel
theorem c2025trl_closed : every (GhostNGram.checkLocal c2025M c2025S 2) c2025trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32249425750) c2025trll c2025trlr (by decide +kernel) c2025trll_closed c2025trlr_closed
theorem c2025trr_closed : every (GhostNGram.checkLocal c2025M c2025S 2) c2025trr.values = true := by
  decide +kernel
theorem c2025tr_closed : every (GhostNGram.checkLocal c2025M c2025S 2) c2025tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1033666331758) c2025trl c2025trr (by decide +kernel) c2025trl_closed c2025trr_closed
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 2) c2025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 974251970) c2025tl c2025tr (by decide +kernel) c2025tl_closed c2025tr_closed
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 16680303297
noncomputable def c2026tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7fccf0c7ccc00c3c303330fcc
noncomputable def c2026tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f7ff10fc73f13fc7c3d
noncomputable def c2026tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2026tll c2026tlr
noncomputable def c2026trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8ff2ffc83f23ff7ffd30cb3f2
noncomputable def c2026trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcffef3f83fecffbffe
noncomputable def c2026tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2026trl c2026trr
noncomputable def c2026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2026tl c2026tr
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2026t⟩
theorem c2026tll_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tll.values = true := by
  decide +kernel
theorem c2026tlr_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tlr.values = true := by
  decide +kernel
theorem c2026tl_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2026tll c2026tlr (by decide +kernel) c2026tll_closed c2026tlr_closed
theorem c2026trl_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026trl.values = true := by
  decide +kernel
theorem c2026trr_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026trr.values = true := by
  decide +kernel
theorem c2026tr_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2026trl c2026trr (by decide +kernel) c2026trl_closed c2026trr_closed
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2026tl c2026tr (by decide +kernel) c2026tl_closed c2026tr_closed
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 16683503297
noncomputable def c2027tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7fcc03c7ccc00c3c303330fcc
noncomputable def c2027tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdcfc4ff1ffc7cfd
noncomputable def c2027tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2027tll c2027tlr
noncomputable def c2027trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbff230fb3f230cbc320fc8ff2
noncomputable def c2027trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcffef3f83fecffbffe
noncomputable def c2027tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2027trl c2027trr
noncomputable def c2027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2027tl c2027tr
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2027t⟩
theorem c2027tll_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tll.values = true := by
  decide +kernel
theorem c2027tlr_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tlr.values = true := by
  decide +kernel
theorem c2027tl_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2027tll c2027tlr (by decide +kernel) c2027tll_closed c2027tlr_closed
theorem c2027trl_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027trl.values = true := by
  decide +kernel
theorem c2027trr_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027trr.values = true := by
  decide +kernel
theorem c2027tr_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2027trl c2027trr (by decide +kernel) c2027trl_closed c2027trr_closed
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2027tl c2027tr (by decide +kernel) c2027tl_closed c2027tr_closed
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 16693103297
noncomputable def c2028tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3300ccc330ccccfc0ff000c3c300fc3ff0
noncomputable def c2028tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f73f13fc7ff103c70f1cf30fccff303f1
noncomputable def c2028tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2028tll c2028tlr
noncomputable def c2028trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fb3f23fcbff2fff4c320ff73fd3ff43f2
noncomputable def c2028trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3fffff803f0ffb3fe3ffb03f
noncomputable def c2028tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2028trl c2028trr
noncomputable def c2028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2028tl c2028tr
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2028t⟩
theorem c2028tll_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tll.values = true := by
  decide +kernel
theorem c2028tlr_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tlr.values = true := by
  decide +kernel
theorem c2028tl_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2028tll c2028tlr (by decide +kernel) c2028tll_closed c2028tlr_closed
theorem c2028trl_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028trl.values = true := by
  decide +kernel
theorem c2028trr_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028trr.values = true := by
  decide +kernel
theorem c2028tr_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2028trl c2028trr (by decide +kernel) c2028trl_closed c2028trr_closed
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2028tl c2028tr (by decide +kernel) c2028tl_closed c2028tr_closed
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 16696303297
noncomputable def c2029tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7fcc03c7ccc00c3c303330fcc
noncomputable def c2029tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f40fdcfc4ff1ffc70fd
noncomputable def c2029tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2029tll c2029tlr
noncomputable def c2029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fcffe0ffb3fefff8c3e3fcbff20fc8ffdfff4c32cfc8cfe
noncomputable def c2029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2029tl c2029tr
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2029t⟩
theorem c2029tll_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tll.values = true := by
  decide +kernel
theorem c2029tlr_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tlr.values = true := by
  decide +kernel
theorem c2029tl_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2029tll c2029tlr (by decide +kernel) c2029tll_closed c2029tlr_closed
theorem c2029tr_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tr.values = true := by
  decide +kernel
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2029tl c2029tr (by decide +kernel) c2029tl_closed c2029tr_closed
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
noncomputable def c2030M : Machine 4 := unpackMachine4 16699503297
noncomputable def c2030tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7fcc03c7ccc00c3c303330fcc
noncomputable def c2030tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdcfc4ff1ffc7cfd
noncomputable def c2030tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2030tll c2030tlr
noncomputable def c2030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fcffe0ffb3fefffb0fe30f80fe3fc8c320fcb3f2ffc8cfe
noncomputable def c2030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2030tl c2030tr
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2030t⟩
theorem c2030tll_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tll.values = true := by
  decide +kernel
theorem c2030tlr_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tlr.values = true := by
  decide +kernel
theorem c2030tl_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2030tll c2030tlr (by decide +kernel) c2030tll_closed c2030tlr_closed
theorem c2030tr_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tr.values = true := by
  decide +kernel
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2030tl c2030tr (by decide +kernel) c2030tl_closed c2030tr_closed
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 16645111297
noncomputable def c2031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1c3c4cfdc330ccc00c3c300333ccc
noncomputable def c2031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcfceff3803fffc83ce0fcb3f23fcb3ce
noncomputable def c2031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2031tl c2031tr
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2031t⟩
theorem c2031tl_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tl.values = true := by
  decide +kernel
theorem c2031tr_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tr.values = true := by
  decide +kernel
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2031tl c2031tr (by decide +kernel) c2031tl_closed c2031tr_closed
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 16648311297
noncomputable def c2032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdf3300f100c3c3033330f1
noncomputable def c2032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fcf38fceff3bff20fcb3f23fc83ce
noncomputable def c2032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2032tl c2032tr
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2032t⟩
theorem c2032tl_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tl.values = true := by
  decide +kernel
theorem c2032tr_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tr.values = true := by
  decide +kernel
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2032tl c2032tr (by decide +kernel) c2032tl_closed c2032tr_closed
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 16651511297
noncomputable def c2033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f403203f70fd33f7ccc03c7c3000c0c3033330f1
noncomputable def c2033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3b03f0f3b3ce3f3800e0338ff20fcb3f2ffcb0ce
noncomputable def c2033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2033tl c2033tr
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2033t⟩
theorem c2033tl_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tl.values = true := by
  decide +kernel
theorem c2033tr_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tr.values = true := by
  decide +kernel
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2033tl c2033tr (by decide +kernel) c2033tl_closed c2033tr_closed
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 16661111297
noncomputable def c2034tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1c99ae345b8000e38d16e1c998e345b8000eb8d16e00038003614000000006018938000180724e00006000038e345b0
noncomputable def c2034tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26e4c68b8cd9b92000e274000468b89d3b931a2e334ec4800389d000f1a2dd11c99c68b7440000000ca04ee4800389d
noncomputable def c2034tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1965350205252) c2034tll c2034tlr
noncomputable def c2034trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xee480719d24cdc01c68980775171a264cdd45c68980760071a269b920000e080000065382000145c4e080770071a26
noncomputable def c2034trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4cdcb8d12bd3370e344af01dcb8d12bd337000048f3b9345c674a6e4d1719d201d8000123c0770e344af
noncomputable def c2034tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2672678083026) c2034trl c2034trr
noncomputable def c2034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1014820242306) c2034tl c2034tr
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xb8d071a517100e31a2c0018000), (unpackWindows 9 3 5 0x39334cdc03b80764dc93b9276240038000), c2034t⟩
theorem c2034tll_closed : every (GhostNGram.checkLocal c2034M c2034S 2) c2034tll.values = true := by
  decide +kernel
theorem c2034tlr_closed : every (GhostNGram.checkLocal c2034M c2034S 2) c2034tlr.values = true := by
  decide +kernel
theorem c2034tl_closed : every (GhostNGram.checkLocal c2034M c2034S 2) c2034tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1965350205252) c2034tll c2034tlr (by decide +kernel) c2034tll_closed c2034tlr_closed
theorem c2034trl_closed : every (GhostNGram.checkLocal c2034M c2034S 2) c2034trl.values = true := by
  decide +kernel
theorem c2034trr_closed : every (GhostNGram.checkLocal c2034M c2034S 2) c2034trr.values = true := by
  decide +kernel
theorem c2034tr_closed : every (GhostNGram.checkLocal c2034M c2034S 2) c2034tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2672678083026) c2034trl c2034trr (by decide +kernel) c2034trl_closed c2034trr_closed
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 2) c2034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1014820242306) c2034tl c2034tr (by decide +kernel) c2034tl_closed c2034tr_closed
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
noncomputable def c2035M : Machine 4 := unpackMachine4 16667511297
noncomputable def c2035tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x75c2f0be0000f0bcef40003cef3bd001d601c2f800038e7774c000000006018938000180000e000d850003de7774c
noncomputable def c2035tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x65382000f785e6b40038e779ad3b120000e080005e7799d01d601cef8000000032813b12000e6740038e179ad
noncomputable def c2035tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31623941088) c2035tll c2035tlr
noncomputable def c2035trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x38e185ba01dd3bc30980760073c26000e39e16c80770070c26000179d0e0800042f3a1e00013bce87807742f0c26
noncomputable def c2035trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x774ef34df01d8000123c07700734df01dd0bcd37cee48e7784e3b92000e138ee48e1784e3b93785e138ee4de7784e
noncomputable def c2035tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038190010) c2035trl c2035trr
noncomputable def c2035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82785154) c2035tl c2035tr
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xbcee39def0b8e179de70bcc039cef085e001c00018000), (unpackWindows 5 3 5 0xee01d876240038000), c2035t⟩
theorem c2035tll_closed : every (GhostNGram.checkLocal c2035M c2035S 2) c2035tll.values = true := by
  decide +kernel
theorem c2035tlr_closed : every (GhostNGram.checkLocal c2035M c2035S 2) c2035tlr.values = true := by
  decide +kernel
theorem c2035tl_closed : every (GhostNGram.checkLocal c2035M c2035S 2) c2035tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31623941088) c2035tll c2035tlr (by decide +kernel) c2035tll_closed c2035tlr_closed
theorem c2035trl_closed : every (GhostNGram.checkLocal c2035M c2035S 2) c2035trl.values = true := by
  decide +kernel
theorem c2035trr_closed : every (GhostNGram.checkLocal c2035M c2035S 2) c2035trr.values = true := by
  decide +kernel
theorem c2035tr_closed : every (GhostNGram.checkLocal c2035M c2035S 2) c2035tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038190010) c2035trl c2035trr (by decide +kernel) c2035trl_closed c2035trr_closed
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 2) c2035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82785154) c2035tl c2035tr (by decide +kernel) c2035tl_closed c2035tr_closed
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 16677111297
noncomputable def c2036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4cfdf3f7ccc00c3c3033300f1
noncomputable def c2036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcffefff83fecfc8ff2ffcb3fe
noncomputable def c2036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2036tl c2036tr
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2036t⟩
theorem c2036tl_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tl.values = true := by
  decide +kernel
theorem c2036tr_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tr.values = true := by
  decide +kernel
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2036tl c2036tr (by decide +kernel) c2036tl_closed c2036tr_closed
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 16680311297
noncomputable def c2037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4cfdf3f7ccc00c3c3033300f1
noncomputable def c2037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcffefff83fecfc8ff2ffcb3fe
noncomputable def c2037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2037tl c2037tr
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2037t⟩
theorem c2037tl_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037tl.values = true := by
  decide +kernel
theorem c2037tr_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037tr.values = true := by
  decide +kernel
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2037tl c2037tr (by decide +kernel) c2037tl_closed c2037tr_closed
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 16683511297
noncomputable def c2038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320fc8cfdf3f4c32f3300f100c3c3033330f1
noncomputable def c2038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff3fe3ffbffe33fbcfe3fcbff2f0f83fe
noncomputable def c2038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2038tl c2038tr
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2038t⟩
theorem c2038tl_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038tl.values = true := by
  decide +kernel
theorem c2038tr_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038tr.values = true := by
  decide +kernel
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2038tl c2038tr (by decide +kernel) c2038tl_closed c2038tr_closed
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 16693111297
noncomputable def c2039tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3300ccc330ccccfc0ff000c3c300fc3ff0
noncomputable def c2039tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f73f13fc7ff103c70f1cf30fccff303f1
noncomputable def c2039tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2039tll c2039tlr
noncomputable def c2039trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fb3f23fcbff2fff4c320ff73fd3ff43f2
noncomputable def c2039trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3fffff803f0ffb3fe3ffb03f
noncomputable def c2039tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2039trl c2039trr
noncomputable def c2039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2039tl c2039tr
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2039t⟩
theorem c2039tll_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tll.values = true := by
  decide +kernel
theorem c2039tlr_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tlr.values = true := by
  decide +kernel
theorem c2039tl_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2039tll c2039tlr (by decide +kernel) c2039tll_closed c2039tlr_closed
theorem c2039trl_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039trl.values = true := by
  decide +kernel
theorem c2039trr_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039trr.values = true := by
  decide +kernel
theorem c2039tr_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2039trl c2039trr (by decide +kernel) c2039trl_closed c2039trr_closed
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2039tl c2039tr (by decide +kernel) c2039tl_closed c2039tr_closed
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
noncomputable def c2040M : Machine 4 := unpackMachine4 16696311297
noncomputable def c2040tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7fcc03c7ccc00c3c303330fcc
noncomputable def c2040tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f40fdcfc4ff1ffc70fd
noncomputable def c2040tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2040tll c2040tlr
noncomputable def c2040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fcffe0ffb3fefff8c3e3fcbff20fc8ffdfff4c32cfc8cfe
noncomputable def c2040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2040tl c2040tr
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2040t⟩
theorem c2040tll_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tll.values = true := by
  decide +kernel
theorem c2040tlr_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tlr.values = true := by
  decide +kernel
theorem c2040tl_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2040tll c2040tlr (by decide +kernel) c2040tll_closed c2040tlr_closed
theorem c2040tr_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tr.values = true := by
  decide +kernel
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2040tl c2040tr (by decide +kernel) c2040tl_closed c2040tr_closed
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 16699511297
noncomputable def c2041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfcbcfdc3c4cfd30c8fccff30ccc00c3c30f3300f1
noncomputable def c2041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff3ffbffec0fccfe0ff80feffc8c3ec3fb3fe
noncomputable def c2041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2041tl c2041tr
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2041t⟩
theorem c2041tl_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tl.values = true := by
  decide +kernel
theorem c2041tr_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tr.values = true := by
  decide +kernel
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2041tl c2041tr (by decide +kernel) c2041tl_closed c2041tr_closed
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
noncomputable def c2042M : Machine 4 := unpackMachine4 16654719297
noncomputable def c2042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cfdf3f4c32f3300f100c3c3033330f1
noncomputable def c2042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fffcce3fcbff2333b03f
noncomputable def c2042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2042tl c2042tr
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2042t⟩
theorem c2042tl_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042tl.values = true := by
  decide +kernel
theorem c2042tr_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042tr.values = true := by
  decide +kernel
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2042tl c2042tr (by decide +kernel) c2042tl_closed c2042tr_closed
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 16680319297
noncomputable def c2043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c83f2f0f4cfdf3f7c3103c4ccc00c3c30f3330f1
noncomputable def c2043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcfffcfec0ffc3e3fcbff233f8cff
noncomputable def c2043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2043tl c2043tr
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2043t⟩
theorem c2043tl_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043tl.values = true := by
  decide +kernel
theorem c2043tr_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043tr.values = true := by
  decide +kernel
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2043tl c2043tr (by decide +kernel) c2043tl_closed c2043tr_closed
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 16683519297
noncomputable def c2044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320fc8cfdf3f4c32f3300f100c3c3033330f1
noncomputable def c2044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfff33fbcfe3fcbff2f0fb03f
noncomputable def c2044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2044tl c2044tr
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2044t⟩
theorem c2044tl_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044tl.values = true := by
  decide +kernel
theorem c2044tr_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044tr.values = true := by
  decide +kernel
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2044tl c2044tr (by decide +kernel) c2044tl_closed c2044tr_closed
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 16686719297
noncomputable def c2045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320fc8cfdf3f4c32f3300f100c3c3033330f1
noncomputable def c2045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff3fb03f3fcbff233fbc3f
noncomputable def c2045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2045tl c2045tr
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2045t⟩
theorem c2045tl_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tl.values = true := by
  decide +kernel
theorem c2045tr_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tr.values = true := by
  decide +kernel
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2045tl c2045tr (by decide +kernel) c2045tl_closed c2045tr_closed
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 16693119297
noncomputable def c2046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3233f7cfd03c4fccff330f10f30cccf3300cc00c3c30c3333cc
noncomputable def c2046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffc0ffc3ff3ff00fccfef3fbff2cfc8ff230fb03f
noncomputable def c2046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2046tl c2046tr
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2046t⟩
theorem c2046tl_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046tl.values = true := by
  decide +kernel
theorem c2046tr_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046tr.values = true := by
  decide +kernel
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2046tl c2046tr (by decide +kernel) c2046tl_closed c2046tr_closed
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 16699519297
noncomputable def c2047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2cfc8ff230c8cfdf3f43f203c4fccff30ccc00c3c30f3330f1
noncomputable def c2047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0fff03fc3ff3ff3ff83fecff8cfe03fb0fef3fbffe
noncomputable def c2047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2047tl c2047tr
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2047t⟩
theorem c2047tl_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tl.values = true := by
  decide +kernel
theorem c2047tr_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tr.values = true := by
  decide +kernel
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2047tl c2047tr (by decide +kernel) c2047tl_closed c2047tr_closed
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 16702719297
noncomputable def c2048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cfdf3f4c32f3300f100c3c3033330f1
noncomputable def c2048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fffcfe3fcbff233fb03f
noncomputable def c2048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2048tl c2048tr
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2048t⟩
theorem c2048tl_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tl.values = true := by
  decide +kernel
theorem c2048tr_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tr.values = true := by
  decide +kernel
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2048tl c2048tr (by decide +kernel) c2048tl_closed c2048tr_closed
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
