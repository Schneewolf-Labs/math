import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part124
noncomputable def c534M : Machine 4 := unpackMachine4 766617477
noncomputable def c534tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaa6b665a6c2a9a80769b003aa01da6c004ad9969b0aa6a00012300088000cac00000000602a9380001808e4e000060004a80769b0
noncomputable def c534tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc8040ead9964ccaa6b69d93300eada764ccaa6a01d93300ea80764cc012b69da6c2a9ada769b003ab69da6c2a9ad9964cc
noncomputable def c534tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63042054576) c534tlll c534tllr
noncomputable def c534tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ab69d9896a9ad99662503ab6659896a9ada766250472000ec76a9a8076625000169d9c453548003b1d7552000ec740ea8076625
noncomputable def c534tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1354ceccb554d52cb32d55d54b2ccb55001ccb32d55d548eccb55000169d9ce40000eccd454d523b32d540070eccb55
noncomputable def c534tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 93939513) c534tlrl c534tlrr
noncomputable def c534tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 93954561) c534tll c534tlr
noncomputable def c534trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x93b4ed55354b2d3b557552cb4ed5400732d3b5575523b4ed540070ed3b55001d3b32d540020ed3b554d523b4ed5400232d3b55
noncomputable def c534trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13548eccada000800016393548003ada7552000eb69354800038275533b4ed540074ed3b55002201d999411c8000382
noncomputable def c534trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328435510101) c534trll c534trlr
noncomputable def c534trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1c3b4eb680074eccada4d523b4eb69d548ed3ada001ccb32b69354ceccada001c3b32b69354b2ccada7552cb32b69d54ceccada
noncomputable def c534trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb89300083b32ba800232ccaea00093b32ba9d54ced3ada7552cb4eb6800732d3ada4d533b4eb680074ed3ada
noncomputable def c534trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328406149850) c534trrl c534trrr
noncomputable def c534tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2015563139802) c534trl c534trr
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2015630248789) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x169daccb00769da6cb4c769cecc65983b300018000), (unpackWindows 9 3 5 0x23903ab54d4008800e75529aa40020000), c534t⟩
theorem c534tlll_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tlll.values = true := by
  decide +kernel
theorem c534tllr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tllr.values = true := by
  decide +kernel
theorem c534tll_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63042054576) c534tlll c534tllr (by decide +kernel) c534tlll_closed c534tllr_closed
theorem c534tlrl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tlrl.values = true := by
  decide +kernel
theorem c534tlrr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tlrr.values = true := by
  decide +kernel
theorem c534tlr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 93939513) c534tlrl c534tlrr (by decide +kernel) c534tlrl_closed c534tlrr_closed
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 93954561) c534tll c534tlr (by decide +kernel) c534tll_closed c534tlr_closed
theorem c534trll_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trll.values = true := by
  decide +kernel
theorem c534trlr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trlr.values = true := by
  decide +kernel
theorem c534trl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328435510101) c534trll c534trlr (by decide +kernel) c534trll_closed c534trlr_closed
theorem c534trrl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trrl.values = true := by
  decide +kernel
theorem c534trrr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trrr.values = true := by
  decide +kernel
theorem c534trr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328406149850) c534trrl c534trrr (by decide +kernel) c534trrl_closed c534trrr_closed
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2015563139802) c534trl c534trr (by decide +kernel) c534trl_closed c534trr_closed
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 2) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2015630248789) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 8447361477
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3cbc323ff00c1fcc8f3c33f0c3c00c03300cf03fc
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3c0f33ffbffe333ff3e33fbc3effc803e0cfbcfe
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 11007361477
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf20307c32fcc8cfc00c0c3c3cf0ffc
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffff80f3333ff3e00fbc3e0cfbcfe
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 21247361477
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ef0f80c10f07c3233f03fc00c03f030f0ffc
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3ff3ffbffe33fbcfe0ff80f3
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 23807361477
noncomputable def c538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccfffffbcfe0ff80f300f80c1f0c8cfc00c0c3c3ff3c3e
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c538t⟩
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  decide +kernel
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 767569477
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0304ccd0f3433c00c033030f0f3c
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03e0cf8ff2fcc8cf2f3cbff2
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 767577477
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3430d333400100c0c3c3cf00c1
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03e0cfbcf2f0c8332fccbff2
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 767585477
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e03cfff2fccbcf200f8ccd3f34f3c00c0c3c0307c32
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 8447681477
noncomputable def c542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3ff80f30cfbff200f8cfefcc80c1f0c8c3c00c03303cf3cf2
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c542t⟩
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  decide +kernel
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 9727681477
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30f3c3f200f8cfe0307c3200c0c3c0c040f2
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 21247681477
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ef0f80c10f07c3233f03fc00c03f030f0ffc
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3ff3ffbffe33fbcfe0ff80f3
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 8447841477
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf20307c32fcc833c00c033030f0f3c
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3c33e3fcbff200f80f3
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 21247841477
noncomputable def c546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ef0f80c10f07c3233f03fc00c03f030f0ffc
noncomputable def c546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3ff3ffbffe33fbcfe0ff80f3
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c546t⟩
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tl.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tr.values = true := by
  decide +kernel
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 764849497
noncomputable def c547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf303cccf300f8ccdf337c33fcf033c3cf0c3c00c3c30f0f00c1
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c547t⟩
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  decide +kernel
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 765017497
noncomputable def c548tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x48f19cdac002200036b0048807cdac03a201f36b2e9b800048c00000000602e9380001808ece00006023bb800048c
noncomputable def c548tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3a9c6726c23bb807c9b00129c6726c00ea007c9b00123c9f36b00e8f27cdac012801f26c2e9b807c9b0
noncomputable def c548tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62530375084) c548tllll c548tlllr
noncomputable def c548tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x23bbf19c4ccba6e01f13323bb807c4ccba6fc671332e9bf27c9b08eefc6726c004a727c9b003a9c9f26c23bbf27c9b0
noncomputable def c548tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2476000f8777748003e1d0476000f874000719c7118eefc9f133000000032010001c6708053748003e1d
noncomputable def c548tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3202957690060) c548tllrl c548tllrr
noncomputable def c548tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3202956773808) c548tlll c548tllr
noncomputable def c548tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20f8ce458eefc9f1894000719c73900003e339163bbf19c625ba6e01f18963bb807c625ba6fc671896e9bf27c625
noncomputable def c548tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1c3e4f1440074f8ce4500083e4f1440004f8ce450000ce33914002338ce45001cce339140024f8ce45
noncomputable def c548tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1895353925) c548tlrll c548tlrlr
noncomputable def c548tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1374b38ce5d04763e3397491d8f8ce5d74763e339753748f8ce5d001cce4f1440024f93c51001d3e4f1477748f8ce5d
noncomputable def c548tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x74773e3397411dcf8ce5d24773e33975374cf8ce5d0476ce3397491db38ce5d7476ce33977774cf8ce5d
noncomputable def c548tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3810898005597) c548tlrrl c548tlrrr
noncomputable def c548tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590953553) c548tlrl c548tlrr
noncomputable def c548tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2000783687197) c548tll c548tlr
noncomputable def c548trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d1db393e5dddd2ce4f97411db393e5d2476ce4f975d1d8f93e5dddd23e4f97411d8f93e5d24763e4f975374b393e5d
noncomputable def c548trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x23c6719b4048807c66d03a201f19b5d1dcf93e5dddd33e4f97411dcf93e5d24773e4f974008807c66d
noncomputable def c548trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1337026231901) c548trlll c548trllr
noncomputable def c548trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xec719c5ce013001f17380ec007c5ce0131c6717380e8f27c66d03a3c6719b4008f27c66d0123c9f19b4002000058e
noncomputable def c548trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4dd20000e0c0024f8ca72001d3e329c8002338ca7203b1c9f17380020f8ca72001c3e329c8007338ca72
noncomputable def c548trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20521141710) c548trlrl c548trlrr
noncomputable def c548trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19580700269) c548trll c548trlr
noncomputable def c548trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13748003bf3001cce2e38c0024f8b8e3001d3e2e38c0070f8b8e304760000e0c000000b89300083e2e38c002338b8e3
noncomputable def c548trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xddd2ce32fcdd1d8f8cbf34dd2ce32fcf7748f8cbf32476000efcdd1d8003bf34dd23e32fcc91d8f8cbf3
noncomputable def c548trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3810843966451) c548trrll c548trrlr
noncomputable def c548trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x24763e4efcd3748f93bf3ddd23e4efcc91dcf8cbf37476ce32fcd374cf8cbf3ddd33e32fcdd1dcf8cbf3
noncomputable def c548trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x74773e4efcf774cf93bf324773e4efcdd1db393bf34dd2ce4efcf774b393bf32476ce4efcd374cf93bf3
noncomputable def c548trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2000800005107) c548trrrl c548trrrr
noncomputable def c548trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 626448190451) c548trrl c548trrr
noncomputable def c548tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3810843952003) c548trl c548trr
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1336959123037) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1c9f38ce007c9f26ce4c7c9cf8c67183e300018000), (unpackWindows 13 3 5 0x3a3b247608ee3bbdd3703a20244008800eddd29ba40020000), c548t⟩
theorem c548tllll_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tllll.values = true := by
  decide +kernel
theorem c548tlllr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tlllr.values = true := by
  decide +kernel
theorem c548tlll_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62530375084) c548tllll c548tlllr (by decide +kernel) c548tllll_closed c548tlllr_closed
theorem c548tllrl_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tllrl.values = true := by
  decide +kernel
theorem c548tllrr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tllrr.values = true := by
  decide +kernel
theorem c548tllr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3202957690060) c548tllrl c548tllrr (by decide +kernel) c548tllrl_closed c548tllrr_closed
theorem c548tll_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3202956773808) c548tlll c548tllr (by decide +kernel) c548tlll_closed c548tllr_closed
theorem c548tlrll_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tlrll.values = true := by
  decide +kernel
theorem c548tlrlr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tlrlr.values = true := by
  decide +kernel
theorem c548tlrl_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1895353925) c548tlrll c548tlrlr (by decide +kernel) c548tlrll_closed c548tlrlr_closed
theorem c548tlrrl_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tlrrl.values = true := by
  decide +kernel
theorem c548tlrrr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tlrrr.values = true := by
  decide +kernel
theorem c548tlrr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3810898005597) c548tlrrl c548tlrrr (by decide +kernel) c548tlrrl_closed c548tlrrr_closed
theorem c548tlr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590953553) c548tlrl c548tlrr (by decide +kernel) c548tlrl_closed c548tlrr_closed
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2000783687197) c548tll c548tlr (by decide +kernel) c548tll_closed c548tlr_closed
theorem c548trlll_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trlll.values = true := by
  decide +kernel
theorem c548trllr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trllr.values = true := by
  decide +kernel
theorem c548trll_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1337026231901) c548trlll c548trllr (by decide +kernel) c548trlll_closed c548trllr_closed
theorem c548trlrl_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trlrl.values = true := by
  decide +kernel
theorem c548trlrr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trlrr.values = true := by
  decide +kernel
theorem c548trlr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20521141710) c548trlrl c548trlrr (by decide +kernel) c548trlrl_closed c548trlrr_closed
theorem c548trl_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19580700269) c548trll c548trlr (by decide +kernel) c548trll_closed c548trlr_closed
theorem c548trrll_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trrll.values = true := by
  decide +kernel
theorem c548trrlr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trrlr.values = true := by
  decide +kernel
theorem c548trrl_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3810843966451) c548trrll c548trrlr (by decide +kernel) c548trrll_closed c548trrlr_closed
theorem c548trrrl_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trrrl.values = true := by
  decide +kernel
theorem c548trrrr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trrrr.values = true := by
  decide +kernel
theorem c548trrr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2000800005107) c548trrrl c548trrrr (by decide +kernel) c548trrrl_closed c548trrrr_closed
theorem c548trr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 626448190451) c548trrl c548trrr (by decide +kernel) c548trrl_closed c548trrr_closed
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3810843952003) c548trl c548trr (by decide +kernel) c548trl_closed c548trr_closed
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 2) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1336959123037) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 765177497
noncomputable def c549tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x11c8003d25012801ea4e400000032010001a76880692a000050d310c00008068430000201000000006023948000180002200032d256a0000201
noncomputable def c549tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3624c9490003a6a00083d3a9a811c8000483b5080000c08002000068e2524002ad44008807a76521880000c0a92b0000a2a
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 16051525) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf43d380018000), (unpackWindows 12 3 5 0x473495a56a0094252400468431886b50843100020000), c549t⟩
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 2) c549tl.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 2) c549tr.values = true := by
  decide +kernel
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 2) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 16051525) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 765337497
noncomputable def c550tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x68076555239c3b2ad360e70ecab4d011d655a0e5d3a8003b1d00003b2acd5d07595683900016558805ce98000aa40000000c806753800018000000000601b538000180001a0002a900da8003b1d
noncomputable def c550tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x239c00266ee0e700099bb74ea0000e0e0e80eca75a036a0000e0c000000969300083b29d688e7000375a839c000dd68047007672a00080001239ce7000048e741c01d9ca88e80eca75a
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986825512277) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xec3b280018000), (unpackWindows 12 3 5 0x74ea06d5ce9c1d023a0e83a0e711ce011c00340020000), c550t⟩
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 2) c550tl.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 2) c550tr.values = true := by
  decide +kernel
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 2) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986825512277) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 765817497
noncomputable def c551tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3040c0d0f0f3fff00c0f00001ff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c551tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fccc00f33f0cc0c3e3c0ccf33303008ffcd00008fccd0fc34f0cd3cf34003e
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c551t⟩
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tl.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tr.values = true := by
  decide +kernel
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 2) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 766137497
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3040c0d0f0f3fff00c0f00001ff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fccc00f33f0cc0c3e3c0ccf33303008ffcd00008fccd0fc34f0cd3cf34003e
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 2) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 766617497
noncomputable def c553tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2e9b807c9b0012bc6726c004a807c9b003aa01f26c2a9b807c9b0aa6e0001232e9b800048c00000000602e9380001808ece00006000088000dac
noncomputable def c553tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3abc6713300ea807c4ccaa6e01f1332e9b807c4cc03abc9f26c2a9bf27c9b0aa6fc6726c2e9bf19c9b0012bc9f26c2e9bf27c9b0
noncomputable def c553tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63067244976) c553tlll c553tllr
noncomputable def c553tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2a9b807c625ba6e01f189400072787114dd2000f87411d8003e1dba6fc9f13300000003201ba6fc6713300eaf27c4ccaa6fc9f1330000719c201
noncomputable def c553tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d3e33154000727873900003e33914007338cc55aa6fc9f1896e9bf27c625aa6fc671896e9bf19c62503abc9f18940007198739
noncomputable def c553tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63067244069) c553tlrl c553tlrr
noncomputable def c553tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2928078865612) c553tll c553tlr
noncomputable def c553trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d54cf8ce5d4dd33e339753748f8ce5d7552ce33975374b38ce5d00093e4f1540074f93c55001c3e4f1540023393c55001cce4f155d548f8ce5d
noncomputable def c553trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d3e32b88002000058e001c3e32b88007338cae275533e4f975374cf93e5d4dd23e4f975d54b393e5d4dd2ce4f974008807c66d
noncomputable def c553trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2015563955805) c553trll c553trlr
noncomputable def c553trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13748003bf375523e32fcc11d80003830000002e24dd548003bf30008ce32bc80024f8caf2001cce4eb880074f93ae200083e32bc93748000383
noncomputable def c553trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4dd33e4efcdd54b393bf34dd2ce4efcdd54cf93bf34dd33e32fcdd548f93bf37552ce32fcd374b38cbf375533e32fcd3748f93bf3
noncomputable def c553trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1336959093747) c553trrl c553trrr
noncomputable def c553tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1895381730) c553trl c553trr
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 553204821) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1c9f38ce007c9f26ce4c7c9cf8c67183e300018000), (unpackWindows 10 3 5 0x11ddd37aa6e0754008800e4dd2eaa40020000), c553t⟩
theorem c553tlll_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tlll.values = true := by
  decide +kernel
theorem c553tllr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tllr.values = true := by
  decide +kernel
theorem c553tll_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63067244976) c553tlll c553tllr (by decide +kernel) c553tlll_closed c553tllr_closed
theorem c553tlrl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tlrl.values = true := by
  decide +kernel
theorem c553tlrr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tlrr.values = true := by
  decide +kernel
theorem c553tlr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63067244069) c553tlrl c553tlrr (by decide +kernel) c553tlrl_closed c553tlrr_closed
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2928078865612) c553tll c553tlr (by decide +kernel) c553tll_closed c553tlr_closed
theorem c553trll_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trll.values = true := by
  decide +kernel
theorem c553trlr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trlr.values = true := by
  decide +kernel
theorem c553trl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2015563955805) c553trll c553trlr (by decide +kernel) c553trll_closed c553trlr_closed
theorem c553trrl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trrl.values = true := by
  decide +kernel
theorem c553trrr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trrr.values = true := by
  decide +kernel
theorem c553trr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1336959093747) c553trrl c553trrr (by decide +kernel) c553trrl_closed c553trrr_closed
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1895381730) c553trl c553trr (by decide +kernel) c553trl_closed c553trr_closed
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 2) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 553204821) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 766777497
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf8ee4d012e0562146f0b8000a29bd2e000143413d8003e25012e01f28e6f4380002010000000c8040098000db4000000006027b48000180390e000080400071dc201
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x13d80004830000003664c97a0003bf225e0002af8a178000abe200083e3afca872000038285e80000e08009807c76d25e8002b17617a000ac5d21c80000e08002000068e
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3232903825489) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x7c1f1c00280018000), (unpackWindows 14 3 5 0x13dde17012f0bd097a001385e04bc2f439c87a1c843900020000), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 2) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3232903825489) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 767577497
noncomputable def c555tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3040c0d0f0f3fff00c0f00001ff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c555tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fccc00f33f0cc0c3e3c0ccf333030c8ffcd000c8fccd0fc34f0cd3cf34003e
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c555t⟩
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tl.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tr.values = true := by
  decide +kernel
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 2) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 767737497
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc340c0d0cc3400010c0f03c3c00307f3f0fc3c3fcf0fccc00030fc0c3fc30ffcc3fff0
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf33ccccff333c0cc003e030f8fc3300fc80c32003c8ffcd3f334f3cd000c80ff2
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 2) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 767897497
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3040c0d0f0f3fff00c0f00001ff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fccc00f33f0cc0c3e3c0ccf333030c8ffcd000c8fccd0fc34f0cd3cf34003e
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 2) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 2044865497
noncomputable def c558tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f033cc0f3ff000f0c3cf3c3f30c3c3c3000c3030ccc33f0
noncomputable def c558tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd3f04cc1f307fc103073fcfff30fc3cf3f3cf3f30c1
noncomputable def c558tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c558tll c558tlr
noncomputable def c558trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccc0f3f0cf3fe30ccf33fcfb33e3cfb03eff3403e0cfb0fe
noncomputable def c558trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333c0cfc33fccf3c3cc0ff03cff333cfcf3ffcff0f
noncomputable def c558tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c558trl c558trr
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c558t⟩
theorem c558tll_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tll.values = true := by
  decide +kernel
theorem c558tlr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tlr.values = true := by
  decide +kernel
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c558tll c558tlr (by decide +kernel) c558tll_closed c558tlr_closed
theorem c558trl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558trl.values = true := by
  decide +kernel
theorem c558trr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558trr.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c558trl c558trr (by decide +kernel) c558trl_closed c558trr_closed
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 4604865497
noncomputable def c559tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333e30cfbc33e000f8f0cdfc334033efccf0333c3ccf0303c000c3f030fc0f000c1
noncomputable def c559tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f33ffccf0333cfcf3ff3cc3ccf033ccf0f3fc3cff033fccf8f033003cc3cf3
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c559t⟩
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tl.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tr.values = true := by
  decide +kernel
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 2) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 5884865497
noncomputable def c560t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f0333c333e3c0cc00f300304f0cd000c3f0300c0f0003e
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c560t⟩
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 2) c560t.values = true := by
  decide +kernel
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 8444865497
noncomputable def c561tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f3f3000c3c300cc3cf0
noncomputable def c561tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf337ffc3cf3f3cf3f00c1
noncomputable def c561tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c561tll c561tlr
noncomputable def c561trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cff3303cff3e00f833e3cfbc33
noncomputable def c561trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3cccff33ff0f3fcfff3f03c0cf
noncomputable def c561tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c561trl c561trr
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c561t⟩
theorem c561tll_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tll.values = true := by
  decide +kernel
theorem c561tlr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tlr.values = true := by
  decide +kernel
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c561tll c561tlr (by decide +kernel) c561tll_closed c561tlr_closed
theorem c561trl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561trl.values = true := by
  decide +kernel
theorem c561trr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561trr.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c561trl c561trr (by decide +kernel) c561trl_closed c561trr_closed
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 14844865497
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd3337ccdfff3f3cf3f00c1f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff33ffcfffcffff3f0fc0ff03cfc33fcccf3e00f833efcfbcf3
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 16124865497
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc343f0d0f0f3fff00c0f000c1ff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3033fcf3333c0ccfc333fccc0c3e0ccf8ffcd3f334f3cd000f83f3e
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 2) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 2) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 2) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 17404865497
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc333e3c0cc00f300304f0cd000c3f0300c0f0003e
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 2) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 18684865497
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff37ccd3f340c1f3f3ffc3334f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffccfff3fff3ff0fcf3f03ffff303cfcf3f0cc33e3cfbf3efcccc3f
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 21244865497
noncomputable def c566tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cf3c03f000c3c30fcc3ff0
noncomputable def c566tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0f04ccdf337ffcf3f03fc3ff00c1
noncomputable def c566tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c566tll c566tlr
noncomputable def c566trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30ffbc33fccff3e00f833e3cf80fe
noncomputable def c566trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffff3f0fcfff3f0fc0ff
noncomputable def c566tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c566trl c566trr
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c566t⟩
theorem c566tll_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tll.values = true := by
  decide +kernel
theorem c566tlr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tlr.values = true := by
  decide +kernel
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c566tll c566tlr (by decide +kernel) c566tll_closed c566tlr_closed
theorem c566trl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566trl.values = true := by
  decide +kernel
theorem c566trr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566trr.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c566trl c566trr (by decide +kernel) c566trl_closed c566trr_closed
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 25084865497
noncomputable def c567tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c567tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff37ccd3f340c1f3f0ffcfff0ccd
noncomputable def c567tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c567tll c567tlr
noncomputable def c567trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f3f3cfc330cf8f3efcfbf33
noncomputable def c567trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0fff3f03ffcff
noncomputable def c567tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c567trl c567trr
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c567t⟩
theorem c567tll_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tll.values = true := by
  decide +kernel
theorem c567tlr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tlr.values = true := by
  decide +kernel
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c567tll c567tlr (by decide +kernel) c567tll_closed c567tlr_closed
theorem c567trl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567trl.values = true := by
  decide +kernel
theorem c567trr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567trr.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c567trl c567trr (by decide +kernel) c567trl_closed c567trr_closed
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 3324873497
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0fc3cfc3303cc30ff3370c13334c3c00c3c30030403e
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 9724873497
noncomputable def c569tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f0fccc3ff300c3c03c30000c03030fc0c3fc30
noncomputable def c569tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0d0c0f03c3c003043ff0ff3c033f0fcfc3fff0
noncomputable def c569tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c569tll c569tlr
noncomputable def c569trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333ff34003e030f8f3cd3c334fccd00f340fcd
noncomputable def c569trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c00f30cc3c0f333f0cc03333ccccff33
noncomputable def c569tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c569trl c569trr
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c569t⟩
theorem c569tll_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tll.values = true := by
  decide +kernel
theorem c569tlr_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tlr.values = true := by
  decide +kernel
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c569tll c569tlr (by decide +kernel) c569tll_closed c569tlr_closed
theorem c569trl_closed : every (GhostNGram.checkLocal c569M c569S 2) c569trl.values = true := by
  decide +kernel
theorem c569trr_closed : every (GhostNGram.checkLocal c569M c569S 2) c569trr.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c569trl c569trr (by decide +kernel) c569trl_closed c569trr_closed
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 2) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 11004873497
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f000c1fcfc3fff00c0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f3ccccff33003cc0c3e3c0ccffcd3f334f3cd000f8fc33
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 2) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 16124873497
noncomputable def c571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3307cc13337c3c00c3c3030f00c1
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccf3c0fbc3303cfcf3
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c571t⟩
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 767457497
noncomputable def c572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c010307cf000c3c3033c0c3c
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03ef0cfffdf3f43fd3ff7032
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c572t⟩
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tl.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 11004913497
noncomputable def c573tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3b2ec9dc3cf2cbb2770003aa2c9dc3cf2a8b277333caa2c9dc001e0002690f3c800a9c400000000601f338000180ccf2000060333c800a9c4
noncomputable def c573tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2799aa2cbe601e6cbb2f980f9800a8d69e66002a358079aa2cbe60008000123800032ecb9e0000000c8040f98003a9d9e66000eb940002a2cbbe
noncomputable def c573tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3520987056604) c573tll c573tlr
noncomputable def c573trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x79c597cb39e67165f2ce7998000cab01e605472ce7998151cb37cea000143f33a800050f03e60000e0c00045973830001765ce0c0000009793
noncomputable def c573trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xccf3765d93f33cc59764f000f765d93cf3cdd9764fccf2054593c003c59764f9e67765f2cc007815164f3cf2054593cf3cc59764f
noncomputable def c573tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32713047219) c573trl c573trr
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2721317833702) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1765e2cb815165d8a8b00050000), (unpackWindows 8 3 5 0xccf279e679981f301e6003c0038000), c573t⟩
theorem c573tll_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tll.values = true := by
  decide +kernel
theorem c573tlr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tlr.values = true := by
  decide +kernel
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3520987056604) c573tll c573tlr (by decide +kernel) c573tll_closed c573tlr_closed
theorem c573trl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trl.values = true := by
  decide +kernel
theorem c573trr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trr.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32713047219) c573trl c573trr (by decide +kernel) c573trl_closed c573trr_closed
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 2) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2721317833702) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 3324929497
noncomputable def c574tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303c03fc03ff03ffc033f0000c3f0303c3c0f3f0
noncomputable def c574tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f4c0fdf03f40fc103ff03ffc00307c03d
noncomputable def c574tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c574tll c574tlr
noncomputable def c574trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff83ffd000f8cffdf0ff433fd03ff7cffd
noncomputable def c574trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cf3cf0ff3cf0cf3c0cc00f303fcc33cf
noncomputable def c574tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c574trl c574trr
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c574t⟩
theorem c574tll_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tll.values = true := by
  decide +kernel
theorem c574tlr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlr.values = true := by
  decide +kernel
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c574tll c574tlr (by decide +kernel) c574tll_closed c574tlr_closed
theorem c574trl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trl.values = true := by
  decide +kernel
theorem c574trr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trr.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c574trl c574trr (by decide +kernel) c574trl_closed c574trr_closed
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 2) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 4604929497
noncomputable def c575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff3ffc0307c3c00c3c3030f03fc
noncomputable def c575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcf3333c0f300fb03ef0cccf3
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c575t⟩
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tl.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tr.values = true := by
  decide +kernel
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 17404929497
noncomputable def c576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03cccfff0fbcfd00fbc330304ffcfff0c3c00c3c300ff0cfd
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c576t⟩
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  decide +kernel
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 16124937497
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fdfcff7f0fdfc0f4f0fd0cff43ffc00304303c000c3f0300cff00fc1
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffcffff003cc0ff33c3fc03fe03ffbfffd0fff4fffd000f8f033
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 2) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 17404937497
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffd000f80fc13c3f433fd0cff03ffc000c3f0300c0f000c1
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffc00f303fccf0ff03ffbfffefc3f803fefcff8f033
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 2) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 2044945497
noncomputable def c579tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc0ff00fcc3f0cfcc0f0c3c00c3030f0c3c3c
noncomputable def c579tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f8cfdf3f403ec304cc13ff3ffc0307cc1
noncomputable def c579tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c579tll c579tlr
noncomputable def c579trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0f333cfcf330cfc33cff8ffefff80f3
noncomputable def c579trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcff03cccf3fcfff3303fccf
noncomputable def c579tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c579trl c579trr
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c579t⟩
theorem c579tll_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tll.values = true := by
  decide +kernel
theorem c579tlr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tlr.values = true := by
  decide +kernel
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c579tll c579tlr (by decide +kernel) c579tll_closed c579tlr_closed
theorem c579trl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579trl.values = true := by
  decide +kernel
theorem c579trr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579trr.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c579trl c579trr (by decide +kernel) c579trl_closed c579trr_closed
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 4604945497
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff8c3fef0ffbc03efc3f4003e00ff800c13cff3f3fcfc0f00030fc0c0303c0cff0f0fd
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfff3c3fcf3ff3ff0cffffccf0cf03f3c3ff3fc3cc0ff3003cff3fe3c0cff0333c3ccfff3
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 2) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 8444945497
noncomputable def c581tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cffc0c3cf0f3f3000c3c300cc3cf0
noncomputable def c581tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd0304cfdf3f4ffcfcf0cfcf3f3ffc
noncomputable def c581tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c581tll c581tlr
noncomputable def c581trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3f0cff3303ccffe00f833e0ffbffe
noncomputable def c581trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3fc0f0fccff3ffcff0f
noncomputable def c581tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c581trl c581trr
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c581t⟩
theorem c581tll_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tll.values = true := by
  decide +kernel
theorem c581tlr_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tlr.values = true := by
  decide +kernel
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c581tll c581tlr (by decide +kernel) c581tll_closed c581tlr_closed
theorem c581trl_closed : every (GhostNGram.checkLocal c581M c581S 1) c581trl.values = true := by
  decide +kernel
theorem c581trr_closed : every (GhostNGram.checkLocal c581M c581S 1) c581trr.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c581trl c581trr (by decide +kernel) c581trl_closed c581trr_closed
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 14844945497
noncomputable def c582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4ffcfff00c1f0f0cfc00c3c3030f3cfc
noncomputable def c582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3ff3fc3fff0cc0f30ff8ffefff83f3
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c582t⟩
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tl.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tr.values = true := by
  decide +kernel
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 16124945497
noncomputable def c583tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fffd0fff4fffd3cff7f0fd0cff7f3fdfc0f43ffc00304303c000c3f0300cff0f0fd
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff03ffc3fff0cffc0ff33c3fcf3ff3c0cc3ffe3fff8f3fe3c3f833fe03ff800f3
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c583t⟩
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tl.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 2) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 17404945497
noncomputable def c584t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc33fe3c0cc00f300304f0fd000c3f0300c0f0003e
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c584t⟩
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 2) c584t.values = true := by
  decide +kernel
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 18684945497
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff8cfdf3f403e33f0ffc00c3c3030f00c1
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3ffffbc3303cccff
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 21244945497
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40c13ff3ffc0f04cfcf3f03f000c3c3030f03fc
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffc3303ccffe03f83fefff83f3
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 22524945497
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff40fc13c3f433fd0cff03ffc000c3f0300c0f000c1
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf0ff3cffc0fff3c0cc00f300ff833fe03ff80ff3
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 2) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 25084945497
noncomputable def c588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff8cfdf3f403e33f0ffc00c3c3030f00c1
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3ffffbc3303cccff
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c588t⟩
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tl.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 16124953497
noncomputable def c589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0cc0f30ffccfdf3f4c3c00c3c30030403e
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c589t⟩
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  decide +kernel
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 17404953497
noncomputable def c590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff03cfcfef0cc3ff00f8cfdf3f4c3c00c3c300304cfe
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c590t⟩
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  decide +kernel
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 766785557
noncomputable def c591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf33e03cf03e0cc803e0cf80cd0304cc13cf003030f3c3cfcf0ccd
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c591t⟩
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  decide +kernel
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 767105557
noncomputable def c592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf333cc03e33343320cfbf3c0307c3c00c0c3c3cf00cd
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c592t⟩
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  decide +kernel
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 9726561597
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e03cc0c100c0c3c0c040f2
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 9726881597
noncomputable def c594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f8c3e03cc0c100c0c3c0c040f2
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c594t⟩
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  decide +kernel
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 11005121597
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00f80f3030403030f0302
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 11005441597
noncomputable def c596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00f80f3030403030f0302
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c596t⟩
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  decide +kernel
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 11006721597
noncomputable def c597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333ccf3033f33ec0f833e03cc3320304cc13cf003030f3c3cfcf003e
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c597t⟩
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  decide +kernel
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 11007041597
noncomputable def c598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf333c0f300f833e33cff3c0307c3c00c0c3c3cf0332
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c598t⟩
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  decide +kernel
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 18684865597
noncomputable def c599tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c599tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8fcdff34ccdf3f3ffc0307ccd
noncomputable def c599tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c599tll c599tlr
noncomputable def c599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffc0ff3cfff3f33fcc3ff3cfff3fcccf3efcfbc3303cfc3f
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c599t⟩
theorem c599tll_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tll.values = true := by
  decide +kernel
theorem c599tlr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tlr.values = true := by
  decide +kernel
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c599tll c599tlr (by decide +kernel) c599tll_closed c599tlr_closed
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  decide +kernel
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part124
