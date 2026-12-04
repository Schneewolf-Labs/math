import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part144
noncomputable def c332M : Machine 4 := unpackMachine4 8896708457
noncomputable def c332tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031003c733cccc3333ccccff333f300c0300f30000c330300fcc03f0c
noncomputable def c332tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c02cf008300230f34cfcdcc008c0cd03334c00d30fc4cff133c34cccd
noncomputable def c332tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c332tll c332tlr
noncomputable def c332trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf30f3cf30f3303cc30f3033ccc03333ccc3f020cc0b3302cfc0800f3
noncomputable def c332trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3ccfcfcffcc03cf30f3c0ff333fcc33f300fccc3f3ccfcc3ff3
noncomputable def c332tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212211) c332trl c332trr
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c332t⟩
theorem c332tll_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tll.values = true := by
  decide +kernel
theorem c332tlr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tlr.values = true := by
  decide +kernel
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c332tll c332tlr (by decide +kernel) c332tll_closed c332tlr_closed
theorem c332trl_closed : every (GhostNGram.checkLocal c332M c332S 2) c332trl.values = true := by
  decide +kernel
theorem c332trr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332trr.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212211) c332trl c332trr (by decide +kernel) c332trl_closed c332trr_closed
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 2) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 10176708457
noncomputable def c333tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4c03103cc43ff0000c330300cfc0300c
noncomputable def c333tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c33f303fccc0f303f34330203c0803f3
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c333t⟩
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tl.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tr.values = true := by
  decide +kernel
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 2) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 11456708457
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302c3c40cdc33703100c0c3030300f1
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cff30f3c3f33c080f3c3cf3f3
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 12736708457
noncomputable def c335tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c335tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdcc340cdc3373f1ccc40f1c3c700d
noncomputable def c335tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c335tll c335tlr
noncomputable def c335trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30ccf3333cccf023008302cc0b033
noncomputable def c335trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3cff333cc3f3cfcc0cf
noncomputable def c335tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c335trl c335trr
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c335t⟩
theorem c335tll_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tll.values = true := by
  decide +kernel
theorem c335tlr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tlr.values = true := by
  decide +kernel
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c335tll c335tlr (by decide +kernel) c335tll_closed c335tlr_closed
theorem c335trl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335trl.values = true := by
  decide +kernel
theorem c335trr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335trr.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c335trl c335trr (by decide +kernel) c335trl_closed c335trr_closed
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 15296708457
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3373cdc3c700d0334fccc0c4c0c00c0c3033300f1
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff0fcf3f33fcc0f3c3ccf020c0b302c0cccf3
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 19136708457
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f02f0cf302c3343023c080f1c3c4c0c00c0c30c0c40cd
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcfffff3f0ff3f3c3cc3f33fcccff
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 21696708457
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30334c031003c40ff10c03033cc000c3303003fc03fcc
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0cfcccff30ffccc0f333f3433020fc08c3f3
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 22976708457
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cd300c400f103fc433cc000c330300c0303fcc
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0cfcccff30ffccc0f333f3433020fc08c3f3
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 2) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 2) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 2) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 24256708457
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33023c080cdc334302c0c40f100c0c3030330f1
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffcff303ff0ffc3cc3f3cf08fc203cf3f3
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 25536708457
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302c3c40cdc33703100c0c3030300f1
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffcff30ffc3f33c080f3c3cf3f3
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 1028457
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30333ff00c03333f0cf3c033f00ffc330f0cfcc030f0cf0c00030cc0c00c30cccc03cf0
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc08330203c080fcd00f34c3cd33f34c0cd33cc400f130cc4c031330c4033103cc4cccd
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 2) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 1188457
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc4300c0f03333f0cc3c33cf0cffc03f300ccc333300f0c000300c0c33030cf0c33f30
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0803020cc08cfcd33334c3cd00008c0cd0303400cd33cc40c31330c4c331003c40ccd
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 2) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 206148457
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc373f1c0340f1c0c7331c3c4ccc3030f0c33c003030c0f303fc0fcc
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303c0380030f08f02030800e0c0b002300b3cdc3343cd000b302
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 590148457
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031330c4300cccfc33ff00f0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30303c0c00030fc080c0e0300cc3cd33f34c0cd33cc400f1333343302
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 2) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 846148457
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc308000e0c00b30020cc0800f1c03c4300c000c33030300c4c0cd
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333003cc0033c00ccc033c3038030e30038300e0303b030e
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 2) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 1230148457
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff3030380333033cc00f130334300c000c33030300c43302
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 2) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 94148457
noncomputable def c348tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0303c0ccf3c333f0cffc33330cfcc00c30000c33030cf0c330f0
noncomputable def c348tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3038000333f3433020fc08c0cd33334cf31330c4c331003c4c3cd
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c348t⟩
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 2) c348tl.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 2) c348tr.values = true := by
  decide +kernel
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 2) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 158148457
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc40f1c3c433100c7031ccc4ccc3030f0c33c003030c0f303fc0fcc
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c003c00c00ecc08f02c038c02000b0020f3730d03370cdcf34302
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 222148457
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300dc3c73f1ccc4fccc0c40f13c30ff03030f3000c0c3033c0ccc
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03000f003003b3023c0b00e3008002c0083cd03370cdcf34302
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 414148457
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf030c031ccfc33ff00c0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0e0000ccfcd0cc083f0230334cccd30cc4cf31003c4c3cd
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 2) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 478148457
noncomputable def c352tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c33c0ff03030f3000c0c30f0c3f30
noncomputable def c352tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd03c70f1cfc4c313f30031c0c7331
noncomputable def c352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c352tll c352tlr
noncomputable def c352trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02cf34002c008ccdcc340cdc3343cd
noncomputable def c352trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03cc38003c00f00ecc08f02003830e
noncomputable def c352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c352trl c352trr
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c352t⟩
theorem c352tll_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tll.values = true := by
  decide +kernel
theorem c352tlr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tlr.values = true := by
  decide +kernel
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c352tll c352tlr (by decide +kernel) c352tll_closed c352tlr_closed
theorem c352trl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352trl.values = true := by
  decide +kernel
theorem c352trr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352trr.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c352trl c352trr (by decide +kernel) c352trl_closed c352trr_closed
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 542148457
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300dc3c73f1ccc4fccc0c40f13c30ff03030f3000c0c3033c0ccc
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03000f003003b3023c0b00e3008002c0083cd03370cdcf34302
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 606148457
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf030c031ccfc33ff00c0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0e0000ccfcd0cc083f0230334cccd30cc4cf31003c4c3cd
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 2) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 734148457
noncomputable def c355tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c33c0ff03030f3000c0c30f0c3f30
noncomputable def c355tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc373f1c0340f13f33031ccc70f1
noncomputable def c355tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c355tll c355tlr
noncomputable def c355trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0b002300b3cdc334ccd0f34002
noncomputable def c355trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc033c0cc30e3c0800ec03b30e
noncomputable def c355tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c355trl c355trr
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c355t⟩
theorem c355tll_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tll.values = true := by
  decide +kernel
theorem c355tlr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tlr.values = true := by
  decide +kernel
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c355tll c355tlr (by decide +kernel) c355tll_closed c355tlr_closed
theorem c355trl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355trl.values = true := by
  decide +kernel
theorem c355trr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355trr.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c355trl c355trr (by decide +kernel) c355trl_closed c355trr_closed
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 798148457
noncomputable def c356tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3c0f330cfcc0ff30cf0c0fc30000c330303c0c33330
noncomputable def c356tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c4300c0f030c0313cfc33ff0cf3c0fcf0ccfc0fff0
noncomputable def c356tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61680) c356tll c356tlr
noncomputable def c356trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf334c0cd0c334cccd33cc43f310f0c4c3310ccc400f1
noncomputable def c356trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc030e03c3800330cc083f020cf34cfcd0ff340c0e
noncomputable def c356tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c356trl c356trr
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c356t⟩
theorem c356tll_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tll.values = true := by
  decide +kernel
theorem c356tlr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tlr.values = true := by
  decide +kernel
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61680) c356tll c356tlr (by decide +kernel) c356tll_closed c356tlr_closed
theorem c356trl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356trl.values = true := by
  decide +kernel
theorem c356trr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356trr.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c356trl c356trr (by decide +kernel) c356trl_closed c356trr_closed
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 2) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 862148457
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031330c4300cccfc33ff00f0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0e000cc3f020f008330200038c3cd33f34c0cd33cc400f1333343002
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 2) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 1054148457
noncomputable def c358tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3c000f0cc3c33330000c33030cf0c33f30
noncomputable def c358tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc4c031330c430cccffc0300c0f0303ccc
noncomputable def c358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c358tll c358tlr
noncomputable def c358trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33334cf0d30334cc0d003c403f130034c30d
noncomputable def c358trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc000e03038330233f3430020f0083f02
noncomputable def c358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c358trl c358trr
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c358t⟩
theorem c358tll_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tll.values = true := by
  decide +kernel
theorem c358tlr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tlr.values = true := by
  decide +kernel
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c358tll c358tlr (by decide +kernel) c358tll_closed c358tlr_closed
theorem c358trl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358trl.values = true := by
  decide +kernel
theorem c358trr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358trr.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c358trl c358trr (by decide +kernel) c358trl_closed c358trr_closed
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 2) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 1118148457
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf030c031ccfc33ff00c0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0e000cccfcd0cc083f0230334cccd30cc4cf31003c4c3cd
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 2) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 1182148457
noncomputable def c360tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c360tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd03370cd0f3700d03c70f1cfc730d
noncomputable def c360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c360tll c360tlr
noncomputable def c360trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03b0c2330800ecc08f02c008c020c080c2
noncomputable def c360trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3330cc333cccc033cc380cec33b033
noncomputable def c360tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c360trl c360trr
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c360t⟩
theorem c360tll_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tll.values = true := by
  decide +kernel
theorem c360tlr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tlr.values = true := by
  decide +kernel
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c360tll c360tlr (by decide +kernel) c360tll_closed c360tlr_closed
theorem c360trl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360trl.values = true := by
  decide +kernel
theorem c360trr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360trr.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c360trl c360trr (by decide +kernel) c360trl_closed c360trr_closed
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 1246148457
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031330c4300cccfc33ff00f0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f303fcc00330fc080c0e003ccc3cd33f34c0cd33cc400f1333343302
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 2) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 238148457
noncomputable def c362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc373f1c0340f1c0c7331c3c4ccc3030f0c33c003030c0f303fc0fcc
noncomputable def c362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf03c0f8c03cf08f02c30803e0c0b002300b3cdc3343cd000b302
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c362t⟩
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tl.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tr.values = true := by
  decide +kernel
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 878148457
noncomputable def c363t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3cff0330cccc0c3e3c0fbf03e0ccf8330230337f002300c40030cc0c0300c003c4f0c2
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3300), c363t⟩
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 2) c363t.values = true := by
  decide +kernel
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 126148457
noncomputable def c364tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c003300c3030cf000c0c303cc0ff0
noncomputable def c364tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f10cc733103c40313c30ccc3f33031
noncomputable def c364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c364tll c364tlr
noncomputable def c364trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30020f373cd00080cdcfc700dcc370cd
noncomputable def c364trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30c03e0c0b3023c0b03e
noncomputable def c364tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c364trl c364trr
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c364t⟩
theorem c364tll_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tll.values = true := by
  decide +kernel
theorem c364tlr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tlr.values = true := by
  decide +kernel
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c364tll c364tlr (by decide +kernel) c364tll_closed c364tlr_closed
theorem c364trl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364trl.values = true := by
  decide +kernel
theorem c364trr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364trr.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c364trl c364trr (by decide +kernel) c364trl_closed c364trr_closed
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 190148457
noncomputable def c365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0373f100340f1c0c7331c3c4ccc3030f0c33c003030c0f303fc0fcc
noncomputable def c365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330c0c3c30c03ecc08f02c0f8c02000b0020f3730d03370cdcf34302
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c365t⟩
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tl.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tr.values = true := by
  decide +kernel
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 254148457
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc373f1c0340f1c0c7331c3c4ccc3030f0c33c003030c0f303fc0fcc
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330c0c3c30c33e00fb03eccfb3023008302000b0cd0f373cdc008f02
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 446148457
noncomputable def c367tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x378b8075ac0de2e3ad6b00002aa6c40c0000a9b1c5378b8003ac00000a9b0600002800040c00000000600a8280001800000a998600002aa6640c
noncomputable def c367tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x544153d9946f001c2ea40004cc32810001360ca04054000381503b7582b13005400002812a36382b1300ed8e0ac4c2a37582b1300000003281
noncomputable def c367tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3817108888256) c367tll c367tlr
noncomputable def c367trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1dbc0eb585d46f15ad61751bc007585d76f001d61751bc0eb585d76f15ac2ea40544153db146f03ac2ea5dbc0eb0ba946f15ac2ea40074153db1
noncomputable def c367trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2c1536230001054d8ec054560a9ee001d582a7b8000415330303b63ac1588a8dd6b05620000382a65800280705222a363ac15880edd6b0562
noncomputable def c367tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2043421612125) c367trl c367trr
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2043331152809) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x56b51d6a01d60a9d6b01d6001c1536560a1c14a9980018000), (unpackWindows 8 3 5 0x3b6546ddbc2378001c02a00028000), c367t⟩
theorem c367tll_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tll.values = true := by
  decide +kernel
theorem c367tlr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tlr.values = true := by
  decide +kernel
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3817108888256) c367tll c367tlr (by decide +kernel) c367tll_closed c367tlr_closed
theorem c367trl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367trl.values = true := by
  decide +kernel
theorem c367trr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367trr.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2043421612125) c367trl c367trr (by decide +kernel) c367trl_closed c367trr_closed
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 2) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2043331152809) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 510148457
noncomputable def c368tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c3fc3ff03030cf000c0c303cc3cf0
noncomputable def c368tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300d03c70f1cfc73313f330310cc4f31
noncomputable def c368tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c368tll c368tlr
noncomputable def c368trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc023f34002c0083cdcc340cdc3373cd
noncomputable def c368trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3ccf80c3c30f03ecc08f0200f833e
noncomputable def c368tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c368trl c368trr
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c368t⟩
theorem c368tll_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tll.values = true := by
  decide +kernel
theorem c368tlr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tlr.values = true := by
  decide +kernel
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c368tll c368tlr (by decide +kernel) c368tll_closed c368tlr_closed
theorem c368trl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368trl.values = true := by
  decide +kernel
theorem c368trr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368trr.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c368trl c368trr (by decide +kernel) c368trl_closed c368trr_closed
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 574148457
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc373f1c0340f1c0c7331c3c4ccc3030f0c33c003030c0f303fc0fcc
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330c0c3c30c33e00fb03eccfb3023008302000b0cd0f373cdc008f02
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 638148457
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031330c4300cccfc33ff00f0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3030030c00030fc080c3e0300cc3cd33f34c0cd33cc400f1333343302
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 766148457
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf030c031ccfc33ff00c0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3e003cccfcd0cc083f0230334cccd30cc4cf31003c4c3cd
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 2) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 830148457
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031330c4300cccfc33ff00f0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3e003cc3f0233f343302000f8c0cd33334300d33cc400f10f034c3cd
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 2) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 1086148457
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf303fcc0c03333f0cffc03c0ccf3c33f30cc3c33c30000c33030cccc003f0
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3e003cc330230f34cfcd0fc080ff130334cf31330c4c331003c4cccd
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 2) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 1150148457
noncomputable def c374tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc330f0cf3c33330000c33030cf0c33f30
noncomputable def c374tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc4cc3130cc43ccc0c0303c0c0c330c031
noncomputable def c374tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c374tll c374tlr
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cc003e030f833020c0083c020fc08c3cd30334cccd30c3403f130034cc0d33c34cfcd
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c374t⟩
theorem c374tll_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tll.values = true := by
  decide +kernel
theorem c374tlr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tlr.values = true := by
  decide +kernel
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c374tll c374tlr (by decide +kernel) c374tll_closed c374tlr_closed
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 2) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 1214148457
noncomputable def c375tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c375tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd03370cd0f3700d03c70f1cfc730d
noncomputable def c375tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c375tll c375tlr
noncomputable def c375trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fb3c23f0803ecc08f02c008c020c083c2
noncomputable def c375trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff333cc3f3cfcc0f3ccf83fecffb0f3
noncomputable def c375tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c375trl c375trr
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c375t⟩
theorem c375tll_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tll.values = true := by
  decide +kernel
theorem c375tlr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tlr.values = true := by
  decide +kernel
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c375tll c375tlr (by decide +kernel) c375tll_closed c375tlr_closed
theorem c375trl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375trl.values = true := by
  decide +kernel
theorem c375trr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375trr.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c375trl c375trr (by decide +kernel) c375trl_closed c375trr_closed
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 1278148457
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031330c4300cccfc33ff00f0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff30fc080c3e003ccc3cd33f34c0cd33cc400f1333343302
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 2) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 1281508457
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc031cc030330cccc330330000c3303000cc0300c
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3303f33020303cc0cd303c40cf1333c43302
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 2) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 2625508457
noncomputable def c378tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf030cf03fc0c0c0cc333000c303030c0f30
noncomputable def c378tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c733103c70f100c7031fc30ccc3f30331
noncomputable def c378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c378tll c378tlr
noncomputable def c378trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0b3cd300bc0203370cdcfc700dcc343cd
noncomputable def c378trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00fc03cc0fc00cc033c0bf02000fc03
noncomputable def c378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c378trl c378trr
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c378t⟩
theorem c378tll_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tll.values = true := by
  decide +kernel
theorem c378tlr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tlr.values = true := by
  decide +kernel
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c378tll c378tlr (by decide +kernel) c378tll_closed c378tlr_closed
theorem c378trl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378trl.values = true := by
  decide +kernel
theorem c378trr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378trr.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c378trl c378trr (by decide +kernel) c378trl_closed c378trr_closed
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 2689508457
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f1ccc40f1c0c4fcc00c43313c30ff03030f3000c0c3033c0ccc
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f300c00f000f3023c0b00330083cdcf340cdc03730dc334302
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 2753508457
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc40f1c3c433100c7031ccc4ccc3030f0c33c003030c0f303fc0fcc
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cc03003c003cc08f02c00cc02000b0020f3730d03370cdcf34302
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 2817508457
noncomputable def c381tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c381tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3400dc03430dc3c43f10cc733103c73f1
noncomputable def c381tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c381tll c381tlr
noncomputable def c381trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc302cc08f02000b002c3343cdcf34c02
noncomputable def c381trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f00f0c3c0cf030c3c3300c303cc0c00f
noncomputable def c381tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c381trl c381trr
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c381t⟩
theorem c381tll_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tll.values = true := by
  decide +kernel
theorem c381tlr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tlr.values = true := by
  decide +kernel
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c381tll c381tlr (by decide +kernel) c381tll_closed c381tlr_closed
theorem c381trl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381trl.values = true := by
  decide +kernel
theorem c381trr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381trr.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c381trl c381trr (by decide +kernel) c381trl_closed c381trr_closed
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 2945508457
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c4300c0f0303ff00cfc333f0cffc03cf00c3c330f0cccc00030cc0c33c30cfcc33cf0
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c3f020300c330203f34cfcd03c0803cd30334cccd33cc4033130cc40f31003c4c3cd
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 2) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 3009508457
noncomputable def c383tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f0cccc33f300c3c03c30000c03030cc0c33c30
noncomputable def c383tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0310c0303c0c000c43ff0cf3c033f0ccfc33ff0
noncomputable def c383tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c383tll c383tlr
noncomputable def c383trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cd00334c0cd33334cf3100cc4c33103cc400f1
noncomputable def c383trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c3f020300c330203f34cfcd00c080f02
noncomputable def c383tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c383trl c383trr
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c383t⟩
theorem c383tll_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tll.values = true := by
  decide +kernel
theorem c383tlr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tlr.values = true := by
  decide +kernel
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c383tll c383tlr (by decide +kernel) c383tll_closed c383tlr_closed
theorem c383trl_closed : every (GhostNGram.checkLocal c383M c383S 2) c383trl.values = true := by
  decide +kernel
theorem c383trr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383trr.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c383trl c383trr (by decide +kernel) c383trl_closed c383trr_closed
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 2) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 3073508457
noncomputable def c384tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c030f0cc3c33330000c33030cf0c33f30
noncomputable def c384tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c43c0c300c73ff00cfc333f00ffc0300c
noncomputable def c384tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c384tll c384tlr
noncomputable def c384trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f34cccd00f3400f130cc40f3133cc4c0cd
noncomputable def c384trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c00030300c0f0233f3400020cc083f02
noncomputable def c384tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c384trl c384trr
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c384t⟩
theorem c384tll_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tll.values = true := by
  decide +kernel
theorem c384tlr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tlr.values = true := by
  decide +kernel
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c384tll c384tlr (by decide +kernel) c384tll_closed c384tlr_closed
theorem c384trl_closed : every (GhostNGram.checkLocal c384M c384S 2) c384trl.values = true := by
  decide +kernel
theorem c384trr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384trr.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c384trl c384trr (by decide +kernel) c384trl_closed c384trr_closed
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 2) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 3137508457
noncomputable def c385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f1ccc40f1c0c4fcc00c43313c30ff03030f3000c0c3033c0ccc
noncomputable def c385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f300c00f000f3023c0b00330083cdcf340cdc03730dc334302
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c385t⟩
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tl.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tr.values = true := by
  decide +kernel
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 3265508457
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03100cc433f00ffc0300c0fcc030f0000c330300ccc03cf0
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c330203c080c3300f340fcd003c4c0cd033340302
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 2) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 3393508457
noncomputable def c387tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330c0c3c30cf000c0c303cc0ff0
noncomputable def c387tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0370f1cfc733100c70310cc40f1
noncomputable def c387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c387tll c387tlr
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c00fc03f033fc0803330cf302f008302cf340cdc3343cd3008f02
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c387t⟩
theorem c387tll_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tll.values = true := by
  decide +kernel
theorem c387tlr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tlr.values = true := by
  decide +kernel
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c387tll c387tlr (by decide +kernel) c387tll_closed c387tlr_closed
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 3457508457
noncomputable def c388tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c388tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3730d03370cdc3c73f10cc733103c700d
noncomputable def c388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c388tll c388tlr
noncomputable def c388trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc033c0ccc33cc08f02300bc020c0bf02
noncomputable def c388trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccf003f00ffccfcf3ffccc0f
noncomputable def c388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c388trl c388trr
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c388t⟩
theorem c388tll_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tll.values = true := by
  decide +kernel
theorem c388tlr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tlr.values = true := by
  decide +kernel
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c388tll c388tlr (by decide +kernel) c388tll_closed c388tlr_closed
theorem c388trl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388trl.values = true := by
  decide +kernel
theorem c388trr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388trr.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c388trl c388trr (by decide +kernel) c388trl_closed c388trr_closed
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 3585508457
noncomputable def c389tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f00f3c000f00fcc33f300c3c33c300ccc33030000c030300f0c33330
noncomputable def c389tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c4cc310f3300031300c4300c0f0303ff00cfc333f0cffc030cc
noncomputable def c389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c389tll c389tlr
noncomputable def c389trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccd3333400cd30c34cf0d3033403f130034cf3130cc40f31003c4cc0d
noncomputable def c389trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c0f03c083f02030cc3c0200c08cfcd30f340fcd0c0083302
noncomputable def c389tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c389trl c389trr
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c389t⟩
theorem c389tll_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tll.values = true := by
  decide +kernel
theorem c389tlr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tlr.values = true := by
  decide +kernel
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c389tll c389tlr (by decide +kernel) c389tll_closed c389tlr_closed
theorem c389trl_closed : every (GhostNGram.checkLocal c389M c389S 2) c389trl.values = true := by
  decide +kernel
theorem c389trr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389trr.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c389trl c389trr (by decide +kernel) c389trl_closed c389trr_closed
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 2) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 3649508457
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c4300c0f0303ff00cfc333f0cffc03cf00c3c330f0cccc00030cc0c33c30cfcc33cf0
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c3f02030cc330203f34cfcd03c0803cd30334cccd33cc4033130cc40f31003c4c3cd
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 2) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 3713508457
noncomputable def c391tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf00c3c330f00f3c33330000c33030cf0c33f30
noncomputable def c391tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc4c031330c4300cccfc03ff0cffc03c0c
noncomputable def c391tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c391tll c391tlr
noncomputable def c391trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3403cd30f34c0cd03cc4cf31003c4cccd
noncomputable def c391trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c0c3300ccc00c20cc080f020fc080cc2
noncomputable def c391tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c391trl c391trr
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c391t⟩
theorem c391tll_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tll.values = true := by
  decide +kernel
theorem c391tlr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tlr.values = true := by
  decide +kernel
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c391tll c391tlr (by decide +kernel) c391tll_closed c391tlr_closed
theorem c391trl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391trl.values = true := by
  decide +kernel
theorem c391trr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391trr.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c391trl c391trr (by decide +kernel) c391trl_closed c391trr_closed
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 2) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 3777508457
noncomputable def c392tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c392tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33430dcc340cdcfc400dccc40f1c3c700d
noncomputable def c392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c392tll c392tlr
noncomputable def c392trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3303ccf0200cf0333008302cf34002c00b302
noncomputable def c392trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf3fcc00f33cc3f3cfcf00f
noncomputable def c392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c392trl c392trr
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c392t⟩
theorem c392tll_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tll.values = true := by
  decide +kernel
theorem c392tlr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tlr.values = true := by
  decide +kernel
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c392tll c392tlr (by decide +kernel) c392tll_closed c392tlr_closed
theorem c392trl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392trl.values = true := by
  decide +kernel
theorem c392trr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392trr.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c392trl c392trr (by decide +kernel) c392trl_closed c392trr_closed
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 3905508457
noncomputable def c393tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf030cf03fc0c0c0cc333000c303030c0f30
noncomputable def c393tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc70f133c7cf1c0c7331fc30ccc3f300f1
noncomputable def c393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c393tll c393tlr
noncomputable def c393trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0b002300bc020f373cdcc340cdc334002
noncomputable def c393trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00fc03cc0fc00cc033c0bf02000fc03
noncomputable def c393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c393trl c393trr
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c393t⟩
theorem c393tll_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tll.values = true := by
  decide +kernel
theorem c393tlr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tlr.values = true := by
  decide +kernel
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c393tll c393tlr (by decide +kernel) c393tll_closed c393tlr_closed
theorem c393trl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393trl.values = true := by
  decide +kernel
theorem c393trr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393trr.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c393trl c393trr (by decide +kernel) c393trl_closed c393trr_closed
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 3969508457
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc40f1c3c433100c7031ccc4ccc3030f0c33c003030c0f303fc0fcc
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f300c00f000f3023c0b003300b3cd000b0cdcc340cd0f34302
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 4033508457
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300dc3c73f1ccc4fccc0c40f13c30ff03030f3000c0c3033c0ccc
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f300c00f000f3023c0b0033008002c0083cd03370cdcf34302
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 4097508457
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f0030c000f0300c33020000c03030000800f130334300c000c33030300c40302
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 2) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 4225508457
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031330c4300cccfc33ff00f0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c0c0f0cc080f020fc08c3cd33f34c0cd33cc400f1333340302
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 2) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 4289508457
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0310f0300031cffc33cf0ccfc0300ccfcc33c30cccc33030000c030300f0c330f0
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c0c0f03c0803020cc083f0230f34c0cd3333400f130cc4cf3100334cfcd
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 2) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part144
