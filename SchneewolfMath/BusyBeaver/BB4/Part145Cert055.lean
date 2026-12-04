import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c4681M : Machine 4 := unpackMachine4 11459044477
noncomputable def c4681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3cf33cf3f203cc3f3cccb0320cc8f0c00c0c0c03c70f2
noncomputable def c4681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4681t⟩
theorem c4681t_closed : every (GhostNGram.checkLocal c4681M c4681S 1) c4681t.values = true := by
  decide +kernel
noncomputable def c4681 : VerifiedNonhalting4 := ⟨c4681M,
  GhostNGram.check_neverHalts c4681M c4681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4681t_closed)⟩
noncomputable def c4682M : Machine 4 := unpackMachine4 15343844477
noncomputable def c4682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ff30cccf3c3ff0f1c0c8ccc00c0c0c03c703e
noncomputable def c4682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4682t⟩
theorem c4682t_closed : every (GhostNGram.checkLocal c4682M c4682S 1) c4682t.values = true := by
  decide +kernel
noncomputable def c4682 : VerifiedNonhalting4 := ⟨c4682M,
  GhostNGram.check_neverHalts c4682M c4682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4682t_closed)⟩
noncomputable def c4683M : Machine 4 := unpackMachine4 16579060477
noncomputable def c4683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ff33cc3ff33340cdc33703200340f1c3c4c0c00c0c3000c700d
noncomputable def c4683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4683t⟩
theorem c4683t_closed : every (GhostNGram.checkLocal c4683M c4683S 1) c4683t.values = true := by
  decide +kernel
noncomputable def c4683 : VerifiedNonhalting4 := ⟨c4683M,
  GhostNGram.check_neverHalts c4683M c4683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4683t_closed)⟩
noncomputable def c4684M : Machine 4 := unpackMachine4 16579076477
noncomputable def c4684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0c8cf3c0fc0f1c3c4c0c00c3c3030c4ccd
noncomputable def c4684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4684t⟩
theorem c4684t_closed : every (GhostNGram.checkLocal c4684M c4684S 1) c4684t.values = true := by
  decide +kernel
noncomputable def c4684 : VerifiedNonhalting4 := ⟨c4684M,
  GhostNGram.check_neverHalts c4684M c4684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4684t_closed)⟩
noncomputable def c4685M : Machine 4 := unpackMachine4 16579116477
noncomputable def c4685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337cf133340f100c0c0cf030cf1
noncomputable def c4685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcf3f33cfcf30cfff3f
noncomputable def c4685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4685tl c4685tr
noncomputable def c4685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4685t⟩
theorem c4685tl_closed : every (GhostNGram.checkLocal c4685M c4685S 1) c4685tl.values = true := by
  decide +kernel
theorem c4685tr_closed : every (GhostNGram.checkLocal c4685M c4685S 1) c4685tr.values = true := by
  decide +kernel
theorem c4685t_closed : every (GhostNGram.checkLocal c4685M c4685S 1) c4685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4685tl c4685tr (by decide +kernel) c4685tl_closed c4685tr_closed
noncomputable def c4685 : VerifiedNonhalting4 := ⟨c4685M,
  GhostNGram.check_neverHalts c4685M c4685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4685t_closed)⟩
noncomputable def c4686M : Machine 4 := unpackMachine4 16579132477
noncomputable def c4686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33cfcf30ffccfdf3f7c0c00c0c0c03c7032
noncomputable def c4686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4686t⟩
theorem c4686t_closed : every (GhostNGram.checkLocal c4686M c4686S 1) c4686t.values = true := by
  decide +kernel
noncomputable def c4686 : VerifiedNonhalting4 := ⟨c4686M,
  GhostNGram.check_neverHalts c4686M c4686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4686t_closed)⟩
noncomputable def c4687M : Machine 4 := unpackMachine4 16579140477
noncomputable def c4687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3cf03233cc3ff33f40f1f0f4c0c00c3c30f0c7cfd
noncomputable def c4687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4687t⟩
theorem c4687t_closed : every (GhostNGram.checkLocal c4687M c4687S 1) c4687t.values = true := by
  decide +kernel
noncomputable def c4687 : VerifiedNonhalting4 := ⟨c4687M,
  GhostNGram.check_neverHalts c4687M c4687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4687t_closed)⟩
noncomputable def c4688M : Machine 4 := unpackMachine4 16579156477
noncomputable def c4688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fccf3f3cc3fff3f40f133f4c0c00c3c30f0c7032
noncomputable def c4688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4688t⟩
theorem c4688t_closed : every (GhostNGram.checkLocal c4688M c4688S 1) c4688t.values = true := by
  decide +kernel
noncomputable def c4688 : VerifiedNonhalting4 := ⟨c4688M,
  GhostNGram.check_neverHalts c4688M c4688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4688t_closed)⟩
noncomputable def c4689M : Machine 4 := unpackMachine4 17894244477
noncomputable def c4689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33cfcf30fff03233fbc0c00c0c0c03c7cfe
noncomputable def c4689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4689t⟩
theorem c4689t_closed : every (GhostNGram.checkLocal c4689M c4689S 1) c4689t.values = true := by
  decide +kernel
noncomputable def c4689 : VerifiedNonhalting4 := ⟨c4689M,
  GhostNGram.check_neverHalts c4689M c4689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4689t_closed)⟩
noncomputable def c4690M : Machine 4 := unpackMachine4 21702244477
noncomputable def c4690tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x268b1daf5d00000000ca0668b0007a349a2676bd0b0a8b0007a342a2c76bd742d49800040c000a76bd0300001daf18000000000602d480000180000a0001030a899daf42c
noncomputable def c4690tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb526001da8d16a00ed7cf44d003b6cf800000ed797000a001da8e934000038245a8000207913435eb9d945a8000e70405435eb9d901500000e0805400edb3e
noncomputable def c4690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56504961) c4690tl c4690tr
noncomputable def c4690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b5e03b40038000), (unpackWindows 10 3 5 0x268b151645a96a4e689951344d002a00028000), c4690t⟩
theorem c4690tl_closed : every (GhostNGram.checkLocal c4690M c4690S 2) c4690tl.values = true := by
  decide +kernel
theorem c4690tr_closed : every (GhostNGram.checkLocal c4690M c4690S 2) c4690tr.values = true := by
  decide +kernel
theorem c4690t_closed : every (GhostNGram.checkLocal c4690M c4690S 2) c4690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56504961) c4690tl c4690tr (by decide +kernel) c4690tl_closed c4690tr_closed
noncomputable def c4690 : VerifiedNonhalting4 := ⟨c4690M,
  GhostNGram.check_neverHalts c4690M c4690S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4690t_closed)⟩
noncomputable def c4691M : Machine 4 := unpackMachine4 21708644477
noncomputable def c4691tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa49c0000e0a529000071e0000b68ca040540000382949c0000e080029d6d40c000b15b5030000456d180000000006000001d6d180000a00010300000003281
noncomputable def c4691tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x94a478c651a9291e3194694a403c651a92900f1946452403c6518054462ba3694a4001e518a8a463192e2a28001e4b8a8a1e3192e015003ae8da9290007946
noncomputable def c4691tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1187826894622) c4691tll c4691tlr
noncomputable def c4691trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x94a403c632e92900f18cb94a4001e2ee92900078bb4524001e2ec000462b697000a001d68d149463194694a518c651a9294631946000003ada5c002c6315a3
noncomputable def c4691trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x541e318d3015118c634e92946318cb452518c632ca8a46318cb452478c632ca8a1e318cb2a2803c632e5291e318cba4a478c632e52946318cb
noncomputable def c4691tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1187827882187) c4691trl c4691trr
noncomputable def c4691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1187858553158) c4691tl c4691tr
noncomputable def c4691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x46313c6203c62b69d6d8c5603ac0038000), (unpackWindows 7 3 5 0x5451149525294a402a00028000), c4691t⟩
theorem c4691tll_closed : every (GhostNGram.checkLocal c4691M c4691S 2) c4691tll.values = true := by
  decide +kernel
theorem c4691tlr_closed : every (GhostNGram.checkLocal c4691M c4691S 2) c4691tlr.values = true := by
  decide +kernel
theorem c4691tl_closed : every (GhostNGram.checkLocal c4691M c4691S 2) c4691tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1187826894622) c4691tll c4691tlr (by decide +kernel) c4691tll_closed c4691tlr_closed
theorem c4691trl_closed : every (GhostNGram.checkLocal c4691M c4691S 2) c4691trl.values = true := by
  decide +kernel
theorem c4691trr_closed : every (GhostNGram.checkLocal c4691M c4691S 2) c4691trr.values = true := by
  decide +kernel
theorem c4691tr_closed : every (GhostNGram.checkLocal c4691M c4691S 2) c4691tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1187827882187) c4691trl c4691trr (by decide +kernel) c4691trl_closed c4691trr_closed
theorem c4691t_closed : every (GhostNGram.checkLocal c4691M c4691S 2) c4691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1187858553158) c4691tl c4691tr (by decide +kernel) c4691tl_closed c4691tr_closed
noncomputable def c4691 : VerifiedNonhalting4 := ⟨c4691M,
  GhostNGram.check_neverHalts c4691M c4691S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4691t_closed)⟩
noncomputable def c4692M : Machine 4 := unpackMachine4 21711844477
noncomputable def c4692tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0cc0cf30300c33fc3cff03c330c3f0f0fc3c0f0000c0c0f000fc00ff0
noncomputable def c4692tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff1fffc40ff13cfc7f3f10ffc7ffcc003c43fccfcf300fcc3ff3033f1
noncomputable def c4692tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c4692tll c4692tlr
noncomputable def c4692trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f30c3cf003333f3bcfce303ccc3cef0f3bc0cef0038c0ce00f380fce
noncomputable def c4692trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffffffff03fff0fff0ffff00ff00fff003f3cfcff3f3003ff03ff
noncomputable def c4692tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c4692trl c4692trr
noncomputable def c4692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c4692tl c4692tr
noncomputable def c4692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c4692t⟩
theorem c4692tll_closed : every (GhostNGram.checkLocal c4692M c4692S 2) c4692tll.values = true := by
  decide +kernel
theorem c4692tlr_closed : every (GhostNGram.checkLocal c4692M c4692S 2) c4692tlr.values = true := by
  decide +kernel
theorem c4692tl_closed : every (GhostNGram.checkLocal c4692M c4692S 2) c4692tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c4692tll c4692tlr (by decide +kernel) c4692tll_closed c4692tlr_closed
theorem c4692trl_closed : every (GhostNGram.checkLocal c4692M c4692S 2) c4692trl.values = true := by
  decide +kernel
theorem c4692trr_closed : every (GhostNGram.checkLocal c4692M c4692S 2) c4692trr.values = true := by
  decide +kernel
theorem c4692tr_closed : every (GhostNGram.checkLocal c4692M c4692S 2) c4692tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c4692trl c4692trr (by decide +kernel) c4692trl_closed c4692trr_closed
theorem c4692t_closed : every (GhostNGram.checkLocal c4692M c4692S 2) c4692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c4692tl c4692tr (by decide +kernel) c4692tl_closed c4692tr_closed
noncomputable def c4692 : VerifiedNonhalting4 := ⟨c4692M,
  GhostNGram.check_neverHalts c4692M c4692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4692t_closed)⟩
noncomputable def c4693M : Machine 4 := unpackMachine4 21724644477
noncomputable def c4693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32ccc80f10fc70323c30ccc00c03f03030fcc
noncomputable def c4693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccf33fcc0ffcc3b0cec3cb3f2c03b3ce
noncomputable def c4693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c4693tl c4693tr
noncomputable def c4693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4693t⟩
theorem c4693tl_closed : every (GhostNGram.checkLocal c4693M c4693S 1) c4693tl.values = true := by
  decide +kernel
theorem c4693tr_closed : every (GhostNGram.checkLocal c4693M c4693S 1) c4693tr.values = true := by
  decide +kernel
theorem c4693t_closed : every (GhostNGram.checkLocal c4693M c4693S 1) c4693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c4693tl c4693tr (by decide +kernel) c4693tl_closed c4693tr_closed
noncomputable def c4693 : VerifiedNonhalting4 := ⟨c4693M,
  GhostNGram.check_neverHalts c4693M c4693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4693t_closed)⟩
noncomputable def c4694M : Machine 4 := unpackMachine4 21727844477
noncomputable def c4694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3332c3c80f10fc70323c30ccc00c03f03030fcc
noncomputable def c4694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccf33fcc0ffcf38c33c03b30ec338f33
noncomputable def c4694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4694tl c4694tr
noncomputable def c4694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4694t⟩
theorem c4694tl_closed : every (GhostNGram.checkLocal c4694M c4694S 1) c4694tl.values = true := by
  decide +kernel
theorem c4694tr_closed : every (GhostNGram.checkLocal c4694M c4694S 1) c4694tr.values = true := by
  decide +kernel
theorem c4694t_closed : every (GhostNGram.checkLocal c4694M c4694S 1) c4694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4694tl c4694tr (by decide +kernel) c4694tl_closed c4694tr_closed
noncomputable def c4694 : VerifiedNonhalting4 := ⟨c4694M,
  GhostNGram.check_neverHalts c4694M c4694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4694t_closed)⟩
noncomputable def c4695M : Machine 4 := unpackMachine4 21740644477
noncomputable def c4695tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f57800038285de0000e080002da328145e003ce170000000328101500000e08a8b80f3854842003ce170002800040c000000006000001d6d180000a75b5032f0800f385c
noncomputable def c4695tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x842e001e6fef0b80079bf000003ada5c00280075a345ea001e6fe1080007bcebc20001ef38a8b8007aae842e0001e7af0b800079e015003aeed91780007bce
noncomputable def c4695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1201114449822) c4695tl c4695tr
noncomputable def c4695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3ada03ac0038000), (unpackWindows 10 3 5 0x2f0bc2172a2e8bd51785e10842002a00028000), c4695t⟩
theorem c4695tl_closed : every (GhostNGram.checkLocal c4695M c4695S 2) c4695tl.values = true := by
  decide +kernel
theorem c4695tr_closed : every (GhostNGram.checkLocal c4695M c4695S 2) c4695tr.values = true := by
  decide +kernel
theorem c4695t_closed : every (GhostNGram.checkLocal c4695M c4695S 2) c4695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1201114449822) c4695tl c4695tr (by decide +kernel) c4695tl_closed c4695tr_closed
noncomputable def c4695 : VerifiedNonhalting4 := ⟨c4695M,
  GhostNGram.check_neverHalts c4695M c4695S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4695t_closed)⟩
noncomputable def c4696M : Machine 4 := unpackMachine4 21743844477
noncomputable def c4696tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaf501396d853d404e5b61ef781395342bde04e54d14f78139534015404e5b6005781395342a9e04e54d0002800050c000000006000001e33180000a78cd431ea78139534
noncomputable def c4696tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa9cb5ea4057a72d7a9015403eedd000000032810001198ca04af5001bb7453d4006edd0aab0015b742aac04e5b61eab01396d87aac0056dd1ef5001bb74
noncomputable def c4696tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2127352272600) c4696tll c4696tlr
noncomputable def c4696trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaf50009ee653d40027b9805500f1ece7bd49cb5f64055000038255ac0003b58055272d7d92bd49cb5f654f7a72d7a97a9e9cb5ea4af7a72d7a97bde9cb5ea54f5272d7d9
noncomputable def c4696trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7aac00273dd56b0009cf7000a001e2acaae8007dc72aac00273dc00000f199755ba0002a7d56e80004837aac0003bb8aab0007eeeb5ba000120deae8000da7
noncomputable def c4696tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2127351029478) c4696trl c4696trr
noncomputable def c4696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732198786985) c4696tl c4696tr
noncomputable def c4696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9c9e3301e200240038000), (unpackWindows 15 3 5 0xab59eab15567bdea7bcaf7bd4f2a9e02bdef529ea2bd402a80028000), c4696t⟩
theorem c4696tll_closed : every (GhostNGram.checkLocal c4696M c4696S 2) c4696tll.values = true := by
  decide +kernel
theorem c4696tlr_closed : every (GhostNGram.checkLocal c4696M c4696S 2) c4696tlr.values = true := by
  decide +kernel
theorem c4696tl_closed : every (GhostNGram.checkLocal c4696M c4696S 2) c4696tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2127352272600) c4696tll c4696tlr (by decide +kernel) c4696tll_closed c4696tlr_closed
theorem c4696trl_closed : every (GhostNGram.checkLocal c4696M c4696S 2) c4696trl.values = true := by
  decide +kernel
theorem c4696trr_closed : every (GhostNGram.checkLocal c4696M c4696S 2) c4696trr.values = true := by
  decide +kernel
theorem c4696tr_closed : every (GhostNGram.checkLocal c4696M c4696S 2) c4696tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2127351029478) c4696trl c4696trr (by decide +kernel) c4696trl_closed c4696trr_closed
theorem c4696t_closed : every (GhostNGram.checkLocal c4696M c4696S 2) c4696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732198786985) c4696tl c4696tr (by decide +kernel) c4696tl_closed c4696tr_closed
noncomputable def c4696 : VerifiedNonhalting4 := ⟨c4696M,
  GhostNGram.check_neverHalts c4696M c4696S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4696t_closed)⟩
noncomputable def c4697M : Machine 4 := unpackMachine4 21753444477
noncomputable def c4697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf10fc40f13f33fcc33c4cccf330c0c00c03f0f0303cc
noncomputable def c4697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33cfcf30fff0fe0ffb03effc703203fb3fe
noncomputable def c4697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c4697tl c4697tr
noncomputable def c4697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4697t⟩
theorem c4697tl_closed : every (GhostNGram.checkLocal c4697M c4697S 1) c4697tl.values = true := by
  decide +kernel
theorem c4697tr_closed : every (GhostNGram.checkLocal c4697M c4697S 1) c4697tr.values = true := by
  decide +kernel
theorem c4697t_closed : every (GhostNGram.checkLocal c4697M c4697S 1) c4697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c4697tl c4697tr (by decide +kernel) c4697tl_closed c4697tr_closed
noncomputable def c4697 : VerifiedNonhalting4 := ⟨c4697M,
  GhostNGram.check_neverHalts c4697M c4697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4697t_closed)⟩
noncomputable def c4698M : Machine 4 := unpackMachine4 21756644477
noncomputable def c4698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcff8cf3c0f8cf23fcb0fe0fc4fcc03c4c0c00c03f03333032
noncomputable def c4698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4698t⟩
theorem c4698t_closed : every (GhostNGram.checkLocal c4698M c4698S 1) c4698t.values = true := by
  decide +kernel
noncomputable def c4698 : VerifiedNonhalting4 := ⟨c4698M,
  GhostNGram.check_neverHalts c4698M c4698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4698t_closed)⟩
noncomputable def c4699M : Machine 4 := unpackMachine4 21759844477
noncomputable def c4699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3ffcffb03ec3f8cf30fc4fcc03c4c0c00c03f03333032
noncomputable def c4699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4699t⟩
theorem c4699t_closed : every (GhostNGram.checkLocal c4699M c4699S 1) c4699t.values = true := by
  decide +kernel
noncomputable def c4699 : VerifiedNonhalting4 := ⟨c4699M,
  GhostNGram.check_neverHalts c4699M c4699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4699t_closed)⟩
noncomputable def c4700M : Machine 4 := unpackMachine4 22982244477
noncomputable def c4700tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2da8b8ae51292a00eb9442da803ae51292a2e2b9442da80001c7000280ebb3400000000600002800040ca4a80001c70002ae2bb34
noncomputable def c4700tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb52475c68bad490007a2e016c001e8ba5491d71a2e951c0000e0ad470000382000075b4a04000456d28101500000e0a5490007a2e
noncomputable def c4700tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c4700tll c4700tlr
noncomputable def c4700trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2da875c572e92a00075bb2da8001d6ee92a1d715cb000003ada5c0002e2b697952515c68bad494571a2e016d15c68b800280075a3
noncomputable def c4700trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2c5715dbb524b8ae34c05b2e2b8d3000a75c576c05b00eb8d32da915c572e54900eb8d3b52403ae34e5492e2b8d3
noncomputable def c4700tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2828845651403) c4700trl c4700trr
noncomputable def c4700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24458500654) c4700tl c4700tr
noncomputable def c4700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x22b89d715c5603ac0038000), (unpackWindows 7 3 5 0x2d8b6a5254b5252a480028000), c4700t⟩
theorem c4700tll_closed : every (GhostNGram.checkLocal c4700M c4700S 2) c4700tll.values = true := by
  decide +kernel
theorem c4700tlr_closed : every (GhostNGram.checkLocal c4700M c4700S 2) c4700tlr.values = true := by
  decide +kernel
theorem c4700tl_closed : every (GhostNGram.checkLocal c4700M c4700S 2) c4700tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c4700tll c4700tlr (by decide +kernel) c4700tll_closed c4700tlr_closed
theorem c4700trl_closed : every (GhostNGram.checkLocal c4700M c4700S 2) c4700trl.values = true := by
  decide +kernel
theorem c4700trr_closed : every (GhostNGram.checkLocal c4700M c4700S 2) c4700trr.values = true := by
  decide +kernel
theorem c4700tr_closed : every (GhostNGram.checkLocal c4700M c4700S 2) c4700tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2828845651403) c4700trl c4700trr (by decide +kernel) c4700trl_closed c4700trr_closed
theorem c4700t_closed : every (GhostNGram.checkLocal c4700M c4700S 2) c4700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24458500654) c4700tl c4700tr (by decide +kernel) c4700tl_closed c4700tr_closed
noncomputable def c4700 : VerifiedNonhalting4 := ⟨c4700M,
  GhostNGram.check_neverHalts c4700M c4700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4700t_closed)⟩
noncomputable def c4701M : Machine 4 := unpackMachine4 22988644477
noncomputable def c4701tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2927000038294a40001c78000456d28101500000e0a5270000382000b18ae8d0000000328100000000600002800040c000a03ae8d00001d6d281
noncomputable def c4701tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x29291e319462d2478c651a92900f19462d2403c651a5291e3194694a4001e51a92900079460168001e4b805a1e3192e016918c64ba52900f1946
noncomputable def c4701tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 775510034206) c4701tll c4701tlr
noncomputable def c4701trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x292900f18cb2d2403c632e92900078bb2d24001e2ee52900f18cb000118ada5c00280075a3a4a518c6518b494631946000003ada5e52900078bb
noncomputable def c4701trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb18c574cb4946318cb016918c632c0029e315d3016878c632e52946318cb94a478c632e9291e318cb2d2478c632e92946318cb
noncomputable def c4701tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24160180427) c4701trl c4701trr
noncomputable def c4701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2553700096326) c4701tl c4701tr
noncomputable def c4701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x118c4f1880f18c5603ac0038000), (unpackWindows 6 3 5 0x5a1692a4a529480028000), c4701t⟩
theorem c4701tll_closed : every (GhostNGram.checkLocal c4701M c4701S 2) c4701tll.values = true := by
  decide +kernel
theorem c4701tlr_closed : every (GhostNGram.checkLocal c4701M c4701S 2) c4701tlr.values = true := by
  decide +kernel
theorem c4701tl_closed : every (GhostNGram.checkLocal c4701M c4701S 2) c4701tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 775510034206) c4701tll c4701tlr (by decide +kernel) c4701tll_closed c4701tlr_closed
theorem c4701trl_closed : every (GhostNGram.checkLocal c4701M c4701S 2) c4701trl.values = true := by
  decide +kernel
theorem c4701trr_closed : every (GhostNGram.checkLocal c4701M c4701S 2) c4701trr.values = true := by
  decide +kernel
theorem c4701tr_closed : every (GhostNGram.checkLocal c4701M c4701S 2) c4701tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24160180427) c4701trl c4701trr (by decide +kernel) c4701trl_closed c4701trr_closed
theorem c4701t_closed : every (GhostNGram.checkLocal c4701M c4701S 2) c4701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2553700096326) c4701tl c4701tr (by decide +kernel) c4701tl_closed c4701tr_closed
noncomputable def c4701 : VerifiedNonhalting4 := ⟨c4701M,
  GhostNGram.check_neverHalts c4701M c4701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4701t_closed)⟩
noncomputable def c4702M : Machine 4 := unpackMachine4 22991844477
noncomputable def c4702tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff10ffc400f1303c7c0f10cf30f3cc000c0300ccc033f3cc
noncomputable def c4702tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fff0fff30f3c00fc03ff3033bc0ce3ffc7fff1300c830f3
noncomputable def c4702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c4702tl c4702tr
noncomputable def c4702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c4702t⟩
theorem c4702tl_closed : every (GhostNGram.checkLocal c4702M c4702S 2) c4702tl.values = true := by
  decide +kernel
theorem c4702tr_closed : every (GhostNGram.checkLocal c4702M c4702S 2) c4702tr.values = true := by
  decide +kernel
theorem c4702t_closed : every (GhostNGram.checkLocal c4702M c4702S 2) c4702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c4702tl c4702tr (by decide +kernel) c4702tl_closed c4702tr_closed
noncomputable def c4702 : VerifiedNonhalting4 := ⟨c4702M,
  GhostNGram.check_neverHalts c4702M c4702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4702t_closed)⟩
noncomputable def c4703M : Machine 4 := unpackMachine4 23004644477
noncomputable def c4703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc83f1c0c8c323330fcc00c0c0c3c300f1
noncomputable def c4703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccf33fcc0ffcc3b0cec3cb3f2c03b3ce
noncomputable def c4703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c4703tl c4703tr
noncomputable def c4703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4703t⟩
theorem c4703tl_closed : every (GhostNGram.checkLocal c4703M c4703S 1) c4703tl.values = true := by
  decide +kernel
theorem c4703tr_closed : every (GhostNGram.checkLocal c4703M c4703S 1) c4703tr.values = true := by
  decide +kernel
theorem c4703t_closed : every (GhostNGram.checkLocal c4703M c4703S 1) c4703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c4703tl c4703tr (by decide +kernel) c4703tl_closed c4703tr_closed
noncomputable def c4703 : VerifiedNonhalting4 := ⟨c4703M,
  GhostNGram.check_neverHalts c4703M c4703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4703t_closed)⟩
noncomputable def c4704M : Machine 4 := unpackMachine4 23007844477
noncomputable def c4704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c83f1c0cb3323330fcc00c0c0c3c300f1
noncomputable def c4704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccf33fcc0ffcf38c33c03b30ec338f33
noncomputable def c4704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4704tl c4704tr
noncomputable def c4704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4704t⟩
theorem c4704tl_closed : every (GhostNGram.checkLocal c4704M c4704S 1) c4704tl.values = true := by
  decide +kernel
theorem c4704tr_closed : every (GhostNGram.checkLocal c4704M c4704S 1) c4704tr.values = true := by
  decide +kernel
theorem c4704t_closed : every (GhostNGram.checkLocal c4704M c4704S 1) c4704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4704tl c4704tr (by decide +kernel) c4704tl_closed c4704tr_closed
noncomputable def c4704 : VerifiedNonhalting4 := ⟨c4704M,
  GhostNGram.check_neverHalts c4704M c4704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4704t_closed)⟩
noncomputable def c4705M : Machine 4 := unpackMachine4 23014244477
noncomputable def c4705tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc400f103fc43ff10cf30f3cc000c0300ccc033f3cc
noncomputable def c4705tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3ffcc3cc03ff30fffc0fefffc4c032303f830f3
noncomputable def c4705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c4705tl c4705tr
noncomputable def c4705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c4705t⟩
theorem c4705tl_closed : every (GhostNGram.checkLocal c4705M c4705S 2) c4705tl.values = true := by
  decide +kernel
theorem c4705tr_closed : every (GhostNGram.checkLocal c4705M c4705S 2) c4705tr.values = true := by
  decide +kernel
theorem c4705t_closed : every (GhostNGram.checkLocal c4705M c4705S 2) c4705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c4705tl c4705tr (by decide +kernel) c4705tl_closed c4705tr_closed
noncomputable def c4705 : VerifiedNonhalting4 := ⟨c4705M,
  GhostNGram.check_neverHalts c4705M c4705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4705t_closed)⟩
noncomputable def c4706M : Machine 4 := unpackMachine4 23036644477
noncomputable def c4706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cc3ffc3f8ff2c0fb3fec0c80f10fc4ccc00c0c0c3f30cf2
noncomputable def c4706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4706t⟩
theorem c4706t_closed : every (GhostNGram.checkLocal c4706M c4706S 1) c4706t.values = true := by
  decide +kernel
noncomputable def c4706 : VerifiedNonhalting4 := ⟨c4706M,
  GhostNGram.check_neverHalts c4706M c4706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4706t_closed)⟩
noncomputable def c4707M : Machine 4 := unpackMachine4 23039844477
noncomputable def c4707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30fff3fec0fb0fe33cc0f10fc4ccc00c0c0c3f33032
noncomputable def c4707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4707t⟩
theorem c4707t_closed : every (GhostNGram.checkLocal c4707M c4707S 1) c4707t.values = true := by
  decide +kernel
noncomputable def c4707 : VerifiedNonhalting4 := ⟨c4707M,
  GhostNGram.check_neverHalts c4707M c4707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4707t_closed)⟩
noncomputable def c4708M : Machine 4 := unpackMachine4 24259044477
noncomputable def c4708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccf30fcf03200c0c0c03c43f2
noncomputable def c4708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4708t⟩
theorem c4708t_closed : every (GhostNGram.checkLocal c4708M c4708S 1) c4708t.values = true := by
  decide +kernel
noncomputable def c4708 : VerifiedNonhalting4 := ⟨c4708M,
  GhostNGram.check_neverHalts c4708M c4708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4708t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
