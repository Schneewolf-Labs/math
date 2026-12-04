import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c2063M : Machine 4 := unpackMachine4 201117577
noncomputable def c2063tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2e6876cef40b4a1db3bd0a52876cef4334a1db3bd0a51c001da500001db3694000000006000004da71800150001da5005a1db3bd0
noncomputable def c2063tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2d1c76cd6d4054366d89da51c001d6d734700075b50000000ca0400034e3281ce6876cef400540000281a51c0000a06947000089d
noncomputable def c2063tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2858868751312) c2063tlll c2063tllr
noncomputable def c2063tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa668d9df34694a3677cd1cd28d9df344b9a3677cd1000ad9df34405a3677cd1a65003b633739400ed8cda51c03b6334b4a3677cd1
noncomputable def c2063tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd9b4e0b39cb677cd12a0a0000e0a8e28000382cd32d9df344b9cb677cd10172d9df344b4cb677cd1a532d9df34699cb677cd1
noncomputable def c2063tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546089487569) c2063tlrl c2063tlrr
noncomputable def c2063tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 795643664589) c2063tll c2063tlr
noncomputable def c2063trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa52803b5d1a94a00ed9bacd2803b66ea94a0000746cd28001dcb8b4a1db372e000b369d03800280ed9a2a528001dcb8b4a00ed9ba
noncomputable def c2063trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xce7276cd17b34c9db345e2e7276cd17a99c9db345e017276cd178b4c9db345ea66803b5d1b39a00ed7460168d9b5d1a94c9db345e
noncomputable def c2063trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797254276934) c2063trll c2063trlr
noncomputable def c2063trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcd2803ae8ec002cdb1a232d2803ae8ee94a00eba3b2e7276c688e99c9db1a232d3276c688e94c9db1a23cd3276c688f39c9db1a23
noncomputable def c2063trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x334a1db1a3bcd2800468ecb4a1db1a3ba52876c68ecb4a0011a3ba66803ae8ef39a00eba3b0168d9ae8ee94a0011a3b
noncomputable def c2063trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797254269499) c2063trrl c2063trrr
noncomputable def c2063tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24861415971) c2063trl c2063trr
noncomputable def c2063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089678) c2063tl c2063tr
noncomputable def c2063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xed9b66d01db369c0038000), (unpackWindows 18 3 5 0x339cd3392e739a6694c969901739cd299a1734cd294a50b4a00b4a51c02a00028000), c2063t⟩
theorem c2063tlll_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063tlll.values = true := by
  decide +kernel
theorem c2063tllr_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063tllr.values = true := by
  decide +kernel
theorem c2063tll_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2858868751312) c2063tlll c2063tllr (by decide +kernel) c2063tlll_closed c2063tllr_closed
theorem c2063tlrl_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063tlrl.values = true := by
  decide +kernel
theorem c2063tlrr_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063tlrr.values = true := by
  decide +kernel
theorem c2063tlr_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546089487569) c2063tlrl c2063tlrr (by decide +kernel) c2063tlrl_closed c2063tlrr_closed
theorem c2063tl_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 795643664589) c2063tll c2063tlr (by decide +kernel) c2063tll_closed c2063tlr_closed
theorem c2063trll_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063trll.values = true := by
  decide +kernel
theorem c2063trlr_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063trlr.values = true := by
  decide +kernel
theorem c2063trl_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797254276934) c2063trll c2063trlr (by decide +kernel) c2063trll_closed c2063trlr_closed
theorem c2063trrl_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063trrl.values = true := by
  decide +kernel
theorem c2063trrr_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063trrr.values = true := by
  decide +kernel
theorem c2063trr_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797254269499) c2063trrl c2063trrr (by decide +kernel) c2063trrl_closed c2063trrr_closed
theorem c2063tr_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24861415971) c2063trl c2063trr (by decide +kernel) c2063trl_closed c2063trr_closed
theorem c2063t_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089678) c2063tl c2063tr (by decide +kernel) c2063tl_closed c2063tr_closed
noncomputable def c2063 : VerifiedNonhalting4 := ⟨c2063M,
  GhostNGram.check_neverHalts c2063M c2063S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2063t_closed)⟩
noncomputable def c2064M : Machine 4 := unpackMachine4 393117577
noncomputable def c2064tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd333f4c031003c40ff103cf0c0fc000c003f003fc00ffc
noncomputable def c2064tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0c33ce0ff3833c30cfc80ff233ff73032033c8300e
noncomputable def c2064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2064tl c2064tr
noncomputable def c2064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2064t⟩
theorem c2064tl_closed : every (GhostNGram.checkLocal c2064M c2064S 2) c2064tl.values = true := by
  decide +kernel
theorem c2064tr_closed : every (GhostNGram.checkLocal c2064M c2064S 2) c2064tr.values = true := by
  decide +kernel
theorem c2064t_closed : every (GhostNGram.checkLocal c2064M c2064S 2) c2064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2064tl c2064tr (by decide +kernel) c2064tl_closed c2064tr_closed
noncomputable def c2064 : VerifiedNonhalting4 := ⟨c2064M,
  GhostNGram.check_neverHalts c2064M c2064S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2064t_closed)⟩
noncomputable def c2065M : Machine 4 := unpackMachine4 457117577
noncomputable def c2065tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f4ccfd003c40ff103cf40ffc300c4c0fc000c00ff000ff00331
noncomputable def c2065tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0c3fc30cf383fce0330c33f203fc830f233ff730320f3c8300e
noncomputable def c2065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2065tl c2065tr
noncomputable def c2065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2065t⟩
theorem c2065tl_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tl.values = true := by
  decide +kernel
theorem c2065tr_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tr.values = true := by
  decide +kernel
theorem c2065t_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2065tl c2065tr (by decide +kernel) c2065tl_closed c2065tr_closed
noncomputable def c2065 : VerifiedNonhalting4 := ⟨c2065M,
  GhostNGram.check_neverHalts c2065M c2065S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2065t_closed)⟩
noncomputable def c2066M : Machine 4 := unpackMachine4 521117577
noncomputable def c2066tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff4cffd03fc4c03d303f4c031003c4c0fc000c00ff003ff003f1
noncomputable def c2066tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c30ff0c33ce0ff3830c300c380f0e0cfc80ff20c03830ce
noncomputable def c2066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2066tl c2066tr
noncomputable def c2066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2066t⟩
theorem c2066tl_closed : every (GhostNGram.checkLocal c2066M c2066S 2) c2066tl.values = true := by
  decide +kernel
theorem c2066tr_closed : every (GhostNGram.checkLocal c2066M c2066S 2) c2066tr.values = true := by
  decide +kernel
theorem c2066t_closed : every (GhostNGram.checkLocal c2066M c2066S 2) c2066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2066tl c2066tr (by decide +kernel) c2066tl_closed c2066tr_closed
noncomputable def c2066 : VerifiedNonhalting4 := ⟨c2066M,
  GhostNGram.check_neverHalts c2066M c2066S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2066t_closed)⟩
noncomputable def c2067M : Machine 4 := unpackMachine4 713117577
noncomputable def c2067tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc4fffc300c400f13c3f0f3fc000c00ff0303f00ffc
noncomputable def c2067tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc33ce0ff3833f30cfc80ff230ff4cffdcc0c8300e
noncomputable def c2067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2067tl c2067tr
noncomputable def c2067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2067t⟩
theorem c2067tl_closed : every (GhostNGram.checkLocal c2067M c2067S 2) c2067tl.values = true := by
  decide +kernel
theorem c2067tr_closed : every (GhostNGram.checkLocal c2067M c2067S 2) c2067tr.values = true := by
  decide +kernel
theorem c2067t_closed : every (GhostNGram.checkLocal c2067M c2067S 2) c2067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2067tl c2067tr (by decide +kernel) c2067tl_closed c2067tr_closed
noncomputable def c2067 : VerifiedNonhalting4 := ⟨c2067M,
  GhostNGram.check_neverHalts c2067M c2067S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2067t_closed)⟩
noncomputable def c2068M : Machine 4 := unpackMachine4 841117577
noncomputable def c2068tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c031003c4fffcffff0c031f03f00ffc000c00ff0303f03ffc
noncomputable def c2068tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330320cfc80ffd33ff7cffd00ff4c3fdf00f4c0fdf03f7c3fd
noncomputable def c2068tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2068tll c2068tlr
noncomputable def c2068trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfce0ff3833ce3cf3bf3cefc038f0cefcfc80ff20c03bf0ce
noncomputable def c2068trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc0ff30ffccfff30cfccf3f3fff38f0f3fc3cff3f3
noncomputable def c2068tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c2068trl c2068trr
noncomputable def c2068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c2068tl c2068tr
noncomputable def c2068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c2068t⟩
theorem c2068tll_closed : every (GhostNGram.checkLocal c2068M c2068S 2) c2068tll.values = true := by
  decide +kernel
theorem c2068tlr_closed : every (GhostNGram.checkLocal c2068M c2068S 2) c2068tlr.values = true := by
  decide +kernel
theorem c2068tl_closed : every (GhostNGram.checkLocal c2068M c2068S 2) c2068tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2068tll c2068tlr (by decide +kernel) c2068tll_closed c2068tlr_closed
theorem c2068trl_closed : every (GhostNGram.checkLocal c2068M c2068S 2) c2068trl.values = true := by
  decide +kernel
theorem c2068trr_closed : every (GhostNGram.checkLocal c2068M c2068S 2) c2068trr.values = true := by
  decide +kernel
theorem c2068tr_closed : every (GhostNGram.checkLocal c2068M c2068S 2) c2068tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c2068trl c2068trr (by decide +kernel) c2068trl_closed c2068trr_closed
theorem c2068t_closed : every (GhostNGram.checkLocal c2068M c2068S 2) c2068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c2068tl c2068tr (by decide +kernel) c2068tl_closed c2068tr_closed
noncomputable def c2068 : VerifiedNonhalting4 := ⟨c2068M,
  GhostNGram.check_neverHalts c2068M c2068S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2068t_closed)⟩
noncomputable def c2069M : Machine 4 := unpackMachine4 1033117577
noncomputable def c2069tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fd003c40ff1303f40ffc000c00ff0303f0c031
noncomputable def c2069tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc3fce0cfcc300ecc0c833f203fc833ce
noncomputable def c2069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2069tl c2069tr
noncomputable def c2069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2069t⟩
theorem c2069tl_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069tl.values = true := by
  decide +kernel
theorem c2069tr_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069tr.values = true := by
  decide +kernel
theorem c2069t_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2069tl c2069tr (by decide +kernel) c2069tl_closed c2069tr_closed
noncomputable def c2069 : VerifiedNonhalting4 := ⟨c2069M,
  GhostNGram.check_neverHalts c2069M c2069S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2069t_closed)⟩
noncomputable def c2070M : Machine 4 := unpackMachine4 1097117577
noncomputable def c2070tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff40ff1303f4c3fd03ff0c031000c00ff0303f000f1
noncomputable def c2070tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff30ff3833f303fcc300ecc0c833f203fc833ce
noncomputable def c2070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2070tl c2070tr
noncomputable def c2070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2070t⟩
theorem c2070tl_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tl.values = true := by
  decide +kernel
theorem c2070tr_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tr.values = true := by
  decide +kernel
theorem c2070t_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2070tl c2070tr (by decide +kernel) c2070tl_closed c2070tr_closed
noncomputable def c2070 : VerifiedNonhalting4 := ⟨c2070M,
  GhostNGram.check_neverHalts c2070M c2070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2070t_closed)⟩
noncomputable def c2071M : Machine 4 := unpackMachine4 1161117577
noncomputable def c2071tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fd03ff40ff1303f403fd03ff0c031000c00ff0303f000f1
noncomputable def c2071tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc3fce0cfcc0ff30c03833cecc0c833f203fc80fce
noncomputable def c2071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2071tl c2071tr
noncomputable def c2071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2071t⟩
theorem c2071tl_closed : every (GhostNGram.checkLocal c2071M c2071S 2) c2071tl.values = true := by
  decide +kernel
theorem c2071tr_closed : every (GhostNGram.checkLocal c2071M c2071S 2) c2071tr.values = true := by
  decide +kernel
theorem c2071t_closed : every (GhostNGram.checkLocal c2071M c2071S 2) c2071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2071tl c2071tr (by decide +kernel) c2071tl_closed c2071tr_closed
noncomputable def c2071 : VerifiedNonhalting4 := ⟨c2071M,
  GhostNGram.check_neverHalts c2071M c2071S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2071t_closed)⟩
noncomputable def c2072M : Machine 4 := unpackMachine4 72965597
noncomputable def c2072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0cc3230383c3c0c40f100c00fcc3f30f1
noncomputable def c2072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2072t⟩
theorem c2072t_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072t.values = true := by
  decide +kernel
noncomputable def c2072 : VerifiedNonhalting4 := ⟨c2072M,
  GhostNGram.check_neverHalts c2072M c2072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2072t_closed)⟩
noncomputable def c2073M : Machine 4 := unpackMachine4 136973597
noncomputable def c2073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340f1c3c70fc00c003c03f3031
noncomputable def c2073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0c3c334c32303b0c3
noncomputable def c2073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2073tl c2073tr
noncomputable def c2073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2073t⟩
theorem c2073tl_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073tl.values = true := by
  decide +kernel
theorem c2073tr_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073tr.values = true := by
  decide +kernel
theorem c2073t_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2073tl c2073tr (by decide +kernel) c2073tl_closed c2073tr_closed
noncomputable def c2073 : VerifiedNonhalting4 := ⟨c2073M,
  GhostNGram.check_neverHalts c2073M c2073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2073t_closed)⟩
noncomputable def c2074M : Machine 4 := unpackMachine4 136981597
noncomputable def c2074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c330c80cdc334c0ec3c703103c70fc00c00fc00c400d
noncomputable def c2074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2074t⟩
theorem c2074t_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074t.values = true := by
  decide +kernel
noncomputable def c2074 : VerifiedNonhalting4 := ⟨c2074M,
  GhostNGram.check_neverHalts c2074M c2074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2074t_closed)⟩
noncomputable def c2075M : Machine 4 := unpackMachine4 136989597
noncomputable def c2075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3003b0cd30c8c0ec3c703103c70fc00c00fc00c40cd
noncomputable def c2075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2075t⟩
theorem c2075t_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075t.values = true := by
  decide +kernel
noncomputable def c2075 : VerifiedNonhalting4 := ⟨c2075M,
  GhostNGram.check_neverHalts c2075M c2075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2075t_closed)⟩
noncomputable def c2076M : Machine 4 := unpackMachine4 137013597
noncomputable def c2076tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c400f1303c40cf1cccc0c0fc000c003300ccc0c031
noncomputable def c2076tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c30cc3b330e0cf0c300e03334cccdcc0cb300e
noncomputable def c2076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2076tl c2076tr
noncomputable def c2076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2076t⟩
theorem c2076tl_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076tl.values = true := by
  decide +kernel
theorem c2076tr_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076tr.values = true := by
  decide +kernel
theorem c2076t_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2076tl c2076tr (by decide +kernel) c2076tl_closed c2076tr_closed
noncomputable def c2076 : VerifiedNonhalting4 := ⟨c2076M,
  GhostNGram.check_neverHalts c2076M c2076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2076t_closed)⟩
noncomputable def c2077M : Machine 4 := unpackMachine4 137029597
noncomputable def c2077tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3130cc4c3fc33ff0c031303f00cfc000c00cf0003f0ccfc
noncomputable def c2077tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333400cd303340ccd33034c30d003c403f130034cf0d
noncomputable def c2077tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c2077tll c2077tlr
noncomputable def c2077trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcc83332cccc83f320f0cb3c3233f343032cc0c80332
noncomputable def c2077trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0c3cce00f0c33c30c0383c0ecf3cb33f2cffc830ce
noncomputable def c2077tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2077trl c2077trr
noncomputable def c2077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c2077tl c2077tr
noncomputable def c2077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2077t⟩
theorem c2077tll_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077tll.values = true := by
  decide +kernel
theorem c2077tlr_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077tlr.values = true := by
  decide +kernel
theorem c2077tl_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c2077tll c2077tlr (by decide +kernel) c2077tll_closed c2077tlr_closed
theorem c2077trl_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077trl.values = true := by
  decide +kernel
theorem c2077trr_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077trr.values = true := by
  decide +kernel
theorem c2077tr_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2077trl c2077trr (by decide +kernel) c2077trl_closed c2077trr_closed
theorem c2077t_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c2077tl c2077tr (by decide +kernel) c2077tl_closed c2077tr_closed
noncomputable def c2077 : VerifiedNonhalting4 := ⟨c2077M,
  GhostNGram.check_neverHalts c2077M c2077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2077t_closed)⟩
noncomputable def c2078M : Machine 4 := unpackMachine4 137037597
noncomputable def c2078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0f30330383033c0f0cdc3c40cdc0c403003f30fc03c4c32
noncomputable def c2078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2078t⟩
theorem c2078t_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078t.values = true := by
  decide +kernel
noncomputable def c2078 : VerifiedNonhalting4 := ⟨c2078M,
  GhostNGram.check_neverHalts c2078M c2078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2078t_closed)⟩
noncomputable def c2079M : Machine 4 := unpackMachine4 137069597
noncomputable def c2079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0cc0ec3f4c320f0c0f1c3c70fc00c00fcc0c40fd
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2079t⟩
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079t.values = true := by
  decide +kernel
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 137093597
noncomputable def c2080tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc4c031003c43ff0000c033f003fc0c0fc
noncomputable def c2080tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0c33ce0ff3b303230ff40ffd33ff4300e
noncomputable def c2080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2080tl c2080tr
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2080t⟩
theorem c2080tl_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tl.values = true := by
  decide +kernel
theorem c2080tr_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tr.values = true := by
  decide +kernel
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2080tl c2080tr (by decide +kernel) c2080tl_closed c2080tr_closed
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 137101597
noncomputable def c2081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1f3c43f1cfc40f1c3c70fc00c00fcc0c4cf1
noncomputable def c2081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0fcce0f0f3c3303bc0e03f70fd30c8cce
noncomputable def c2081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2081tl c2081tr
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2081t⟩
theorem c2081tl_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tl.values = true := by
  decide +kernel
theorem c2081tr_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tr.values = true := by
  decide +kernel
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2081tl c2081tr (by decide +kernel) c2081tl_closed c2081tr_closed
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 137109597
noncomputable def c2082tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff40ff1303f403fd03ff0c031000c00ff0303f000f1
noncomputable def c2082tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c33ce0ff3833c303fc83ff233ff730320cfc8300e
noncomputable def c2082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2082tl c2082tr
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2082t⟩
theorem c2082tl_closed : every (GhostNGram.checkLocal c2082M c2082S 2) c2082tl.values = true := by
  decide +kernel
theorem c2082tr_closed : every (GhostNGram.checkLocal c2082M c2082S 2) c2082tr.values = true := by
  decide +kernel
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 2) c2082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2082tl c2082tr (by decide +kernel) c2082tl_closed c2082tr_closed
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 137117597
noncomputable def c2083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0cc0ec3f4c320f0c0f1c3c70fc00c00fcc0c40fd
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2083t⟩
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083t.values = true := by
  decide +kernel
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 200973597
noncomputable def c2084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3c338c0e03383c300340f1c3c70fc00c00fcc0c4c32
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2084t⟩
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084t.values = true := by
  decide +kernel
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 200981597
noncomputable def c2085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c30338c32303b0cec3c703103c70fc00c00fc00c400d
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2085t⟩
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085t.values = true := by
  decide +kernel
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 200989597
noncomputable def c2086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1c3c43f1cfc70fcc0c70f000c00f003f00f1
noncomputable def c2086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0ffc3f3383c3cf0c0cec338c32c0340323038cce
noncomputable def c2086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2086tl c2086tr
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2086t⟩
theorem c2086tl_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086tl.values = true := by
  decide +kernel
theorem c2086tr_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086tr.values = true := by
  decide +kernel
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2086tl c2086tr (by decide +kernel) c2086tl_closed c2086tr_closed
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
noncomputable def c2087M : Machine 4 := unpackMachine4 200997597
noncomputable def c2087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff100373f1c3c43f13fc70fcc0c70f000c00f003f00f1
noncomputable def c2087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0ffc3000c3c3cf0f0ce3338c0e00c8c32033bcce
noncomputable def c2087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2087tl c2087tr
noncomputable def c2087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2087t⟩
theorem c2087tl_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tl.values = true := by
  decide +kernel
theorem c2087tr_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tr.values = true := by
  decide +kernel
theorem c2087t_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2087tl c2087tr (by decide +kernel) c2087tl_closed c2087tr_closed
noncomputable def c2087 : VerifiedNonhalting4 := ⟨c2087M,
  GhostNGram.check_neverHalts c2087M c2087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2087t_closed)⟩
noncomputable def c2088M : Machine 4 := unpackMachine4 201013597
noncomputable def c2088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c70fc00c303003f3031
noncomputable def c2088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0c0ce30c8c0ef03b0ce
noncomputable def c2088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2088tl c2088tr
noncomputable def c2088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2088t⟩
theorem c2088tl_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088tl.values = true := by
  decide +kernel
theorem c2088tr_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088tr.values = true := by
  decide +kernel
theorem c2088t_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2088tl c2088tr (by decide +kernel) c2088tl_closed c2088tr_closed
noncomputable def c2088 : VerifiedNonhalting4 := ⟨c2088M,
  GhostNGram.check_neverHalts c2088M c2088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2088t_closed)⟩
noncomputable def c2089M : Machine 4 := unpackMachine4 201021597
noncomputable def c2089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c30338c32303b0cec3c703103c70fc00c00fc00c400d
noncomputable def c2089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2089t⟩
theorem c2089t_closed : every (GhostNGram.checkLocal c2089M c2089S 1) c2089t.values = true := by
  decide +kernel
noncomputable def c2089 : VerifiedNonhalting4 := ⟨c2089M,
  GhostNGram.check_neverHalts c2089M c2089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2089t_closed)⟩
noncomputable def c2090M : Machine 4 := unpackMachine4 201029597
noncomputable def c2090tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf130cc4cf31300c4c3fc33ff0cc31303f03cf0003f030f0000c000f0033c0ccfc
noncomputable def c2090tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cdc03370ccdc3c34c30d03c34cf0d00c370c0d33034c00d00037000d03037030d
noncomputable def c2090tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c2090tll c2090tlr
noncomputable def c2090trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330f233ccb3f32ccccb3c3230cc80f32330cb3032030c8c032c3f3400320c0c83c32
noncomputable def c2090trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fc300f0c33c330f38ccce0f338cfce0c33800ce30338300eccfcb3ff20f0380cce
noncomputable def c2090tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c2090trl c2090trr
noncomputable def c2090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c2090tl c2090tr
noncomputable def c2090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2090t⟩
theorem c2090tll_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090tll.values = true := by
  decide +kernel
theorem c2090tlr_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090tlr.values = true := by
  decide +kernel
theorem c2090tl_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c2090tll c2090tlr (by decide +kernel) c2090tll_closed c2090tlr_closed
theorem c2090trl_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090trl.values = true := by
  decide +kernel
theorem c2090trr_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090trr.values = true := by
  decide +kernel
theorem c2090tr_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c2090trl c2090trr (by decide +kernel) c2090trl_closed c2090trr_closed
theorem c2090t_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c2090tl c2090tr (by decide +kernel) c2090tl_closed c2090tr_closed
noncomputable def c2090 : VerifiedNonhalting4 := ⟨c2090M,
  GhostNGram.check_neverHalts c2090M c2090S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2090t_closed)⟩
noncomputable def c2091M : Machine 4 := unpackMachine4 201069597
noncomputable def c2091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3c338c0e03383c300f40f1c3c70fc00c00fcc0c4c32
noncomputable def c2091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2091t⟩
theorem c2091t_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091t.values = true := by
  decide +kernel
noncomputable def c2091 : VerifiedNonhalting4 := ⟨c2091M,
  GhostNGram.check_neverHalts c2091M c2091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2091t_closed)⟩
noncomputable def c2092M : Machine 4 := unpackMachine4 201093597
noncomputable def c2092tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f7003df00f433f1300c400f103fc4c0fc03fc03ff000fc00030303c0f0f00cfc00ffc
noncomputable def c2092tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc30ff3833c30cf38f0ce00f380fce0c038cffdcc0c833fd00ff4c3fd03ff4c0ce
noncomputable def c2092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2092tl c2092tr
noncomputable def c2092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2092t⟩
theorem c2092tl_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092tl.values = true := by
  decide +kernel
theorem c2092tr_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092tr.values = true := by
  decide +kernel
theorem c2092t_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2092tl c2092tr (by decide +kernel) c2092tl_closed c2092tr_closed
noncomputable def c2092 : VerifiedNonhalting4 := ⟨c2092M,
  GhostNGram.check_neverHalts c2092M c2092S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2092t_closed)⟩
noncomputable def c2093M : Machine 4 := unpackMachine4 201101597
noncomputable def c2093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3c338c0e03383c300f40f1c3c70fc00c00fcc0c4c32
noncomputable def c2093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2093t⟩
theorem c2093t_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093t.values = true := by
  decide +kernel
noncomputable def c2093 : VerifiedNonhalting4 := ⟨c2093M,
  GhostNGram.check_neverHalts c2093M c2093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2093t_closed)⟩
noncomputable def c2094M : Machine 4 := unpackMachine4 201109597
noncomputable def c2094tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ff40ffd303f7003d003f403fd003c40ffc300c40ff0000c033f0303f00ff1
noncomputable def c2094tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0c0fc303f3803ce0cf383fce0c0380ff20ffc803f2cc0c8c0f20cfc8c0ce
noncomputable def c2094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2094tl c2094tr
noncomputable def c2094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2094t⟩
theorem c2094tl_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094tl.values = true := by
  decide +kernel
theorem c2094tr_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094tr.values = true := by
  decide +kernel
theorem c2094t_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2094tl c2094tr (by decide +kernel) c2094tl_closed c2094tr_closed
noncomputable def c2094 : VerifiedNonhalting4 := ⟨c2094M,
  GhostNGram.check_neverHalts c2094M c2094S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2094t_closed)⟩
noncomputable def c2095M : Machine 4 := unpackMachine4 201117597
noncomputable def c2095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203c70f100f403100c00fcc3f3031
noncomputable def c2095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0c330380cec33b0c3
noncomputable def c2095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2095tl c2095tr
noncomputable def c2095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2095t⟩
theorem c2095tl_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tl.values = true := by
  decide +kernel
theorem c2095tr_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tr.values = true := by
  decide +kernel
theorem c2095t_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2095tl c2095tr (by decide +kernel) c2095tl_closed c2095tr_closed
noncomputable def c2095 : VerifiedNonhalting4 := ⟨c2095M,
  GhostNGram.check_neverHalts c2095M c2095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2095t_closed)⟩
noncomputable def c2096M : Machine 4 := unpackMachine4 1544965597
noncomputable def c2096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80f1c3c70fc00c003c03f3031
noncomputable def c2096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033f3c3030f0c30f0cfc3
noncomputable def c2096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2096tl c2096tr
noncomputable def c2096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2096t⟩
theorem c2096tl_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tl.values = true := by
  decide +kernel
theorem c2096tr_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tr.values = true := by
  decide +kernel
theorem c2096t_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2096tl c2096tr (by decide +kernel) c2096tl_closed c2096tr_closed
noncomputable def c2096 : VerifiedNonhalting4 := ⟨c2096M,
  GhostNGram.check_neverHalts c2096M c2096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2096t_closed)⟩
noncomputable def c2097M : Machine 4 := unpackMachine4 4104965597
noncomputable def c2097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf3f0c0cf0f0c00e303b3c3c3c703103c70fc00c00fc00c4c32
noncomputable def c2097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2097t⟩
theorem c2097t_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097t.values = true := by
  decide +kernel
noncomputable def c2097 : VerifiedNonhalting4 := ⟨c2097M,
  GhostNGram.check_neverHalts c2097M c2097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2097t_closed)⟩
noncomputable def c2098M : Machine 4 := unpackMachine4 9224965597
noncomputable def c2098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f10cc73313cc73fc3ff30fc00c00fc0ff3031
noncomputable def c2098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf3f0c0cfc33cc0e0f0cff233cbcf2ffcb3c3
noncomputable def c2098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2098tl c2098tr
noncomputable def c2098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2098t⟩
theorem c2098tl_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tl.values = true := by
  decide +kernel
theorem c2098tr_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tr.values = true := by
  decide +kernel
theorem c2098t_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2098tl c2098tr (by decide +kernel) c2098tl_closed c2098tr_closed
noncomputable def c2098 : VerifiedNonhalting4 := ⟨c2098M,
  GhostNGram.check_neverHalts c2098M c2098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2098t_closed)⟩
noncomputable def c2099M : Machine 4 := unpackMachine4 14344965597
noncomputable def c2099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffcf0cc0e0f0cfc3c3c703103c40fc00c0c3cc3f0c32
noncomputable def c2099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2099t⟩
theorem c2099t_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099t.values = true := by
  decide +kernel
noncomputable def c2099 : VerifiedNonhalting4 := ⟨c2099M,
  GhostNGram.check_neverHalts c2099M c2099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2099t_closed)⟩
noncomputable def c2100M : Machine 4 := unpackMachine4 16904965597
noncomputable def c2100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff3c330383c33f0c0f1c3c70fc00c00fcc0c4c32
noncomputable def c2100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2100t⟩
theorem c2100t_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100t.values = true := by
  decide +kernel
noncomputable def c2100 : VerifiedNonhalting4 := ⟨c2100M,
  GhostNGram.check_neverHalts c2100M c2100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2100t_closed)⟩
noncomputable def c2101M : Machine 4 := unpackMachine4 392973597
noncomputable def c2101tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cc0cf30cf0c0fc3003c0ccc33330000c3003000cc300f0
noncomputable def c2101tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f133fc4c0f1033c4ccf1303f0c03103cf30f3c33cf000f1
noncomputable def c2101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c2101tll c2101tlr
noncomputable def c2101trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3330e0fc38300ecc038330e03334cccd30c34cf0d303373032
noncomputable def c2101trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf0c3cc3cf30c33c33030c0cc3cc33b3cceccf38ccc3
noncomputable def c2101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c2101trl c2101trr
noncomputable def c2101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c2101tl c2101tr
noncomputable def c2101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2101t⟩
theorem c2101tll_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tll.values = true := by
  decide +kernel
theorem c2101tlr_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tlr.values = true := by
  decide +kernel
theorem c2101tl_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c2101tll c2101tlr (by decide +kernel) c2101tll_closed c2101tlr_closed
theorem c2101trl_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101trl.values = true := by
  decide +kernel
theorem c2101trr_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101trr.values = true := by
  decide +kernel
theorem c2101tr_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c2101trl c2101trr (by decide +kernel) c2101trl_closed c2101trr_closed
theorem c2101t_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c2101tl c2101tr (by decide +kernel) c2101tl_closed c2101tr_closed
noncomputable def c2101 : VerifiedNonhalting4 := ⟨c2101M,
  GhostNGram.check_neverHalts c2101M c2101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2101t_closed)⟩
noncomputable def c2102M : Machine 4 := unpackMachine4 392981597
noncomputable def c2102tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xebac0000a04ace9e34cb8ebba78d32e00560000281ebac001e2500001e3a894000000006000006a281800158001e2524ae9e34cb8
noncomputable def c2102tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xac91e34565649403c7b45d2500f1ed192a478d15940564751ea10001140ca055d70000b1d775c0002c7552500f1ed1
noncomputable def c2102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2102tll c2102tlr
noncomputable def c2102trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x758a0000e099d74699975775d1a665d4ac2800038274951a665d40564699975675c03c7ba5525469997564951a665d55d74699975
noncomputable def c2102trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1dd700f1a5b000a03c74cd5d700f1a5b675c03c696cace9e3a746000ba8a183a4ae8007746ebba001dd180004751403
noncomputable def c2102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090190) c2102trl c2102trr
noncomputable def c2102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4048306783589) c2102tl c2102tr
noncomputable def c2102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x78e8f1a475101e3a8a00038000), (unpackWindows 16 3 5 0xebba56764aef5d6eba4564a4a93bae675caeb80563a4a6494a9280028000), c2102t⟩
theorem c2102tll_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tll.values = true := by
  decide +kernel
theorem c2102tlr_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tlr.values = true := by
  decide +kernel
theorem c2102tl_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2102tll c2102tlr (by decide +kernel) c2102tll_closed c2102tlr_closed
theorem c2102trl_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102trl.values = true := by
  decide +kernel
theorem c2102trr_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102trr.values = true := by
  decide +kernel
theorem c2102tr_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090190) c2102trl c2102trr (by decide +kernel) c2102trl_closed c2102trr_closed
theorem c2102t_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4048306783589) c2102tl c2102tr (by decide +kernel) c2102tl_closed c2102tr_closed
noncomputable def c2102 : VerifiedNonhalting4 := ⟨c2102M,
  GhostNGram.check_neverHalts c2102M c2102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2102t_closed)⟩
noncomputable def c2103M : Machine 4 := unpackMachine4 392989597
noncomputable def c2103tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6658001e32335500078c85658001e3200001df67940000000060000059e81800154001de52b5500078c8
noncomputable def c2103tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcd6a03c6aa40553ecfca1ad6a03c6aa7355000091d0000000ca040003d03281ad540002475996000091d
noncomputable def c2103tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014401) c2103tll c2103tlr
noncomputable def c2103trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000143aaa90000382cb240000e0959600efcd9666a03c6aa4aac80f1ab1cb3203c6ac4aa28000382
noncomputable def c2103trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa03becad99a80075460000fb3d00f35a8007546cb32001d8f8aac9df663ead6a001d51959a8007546
noncomputable def c2103tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 765363470) c2103trl c2103trr
noncomputable def c2103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1484583279273) c2103tl c2103tr
noncomputable def c2103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xefb3ecf01df67a00038000), (unpackWindows 13 3 5 0x65992ab2ccd559ae6b5ad6accb159666aaad5402a80028000), c2103t⟩
theorem c2103tll_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tll.values = true := by
  decide +kernel
theorem c2103tlr_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tlr.values = true := by
  decide +kernel
theorem c2103tl_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014401) c2103tll c2103tlr (by decide +kernel) c2103tll_closed c2103tlr_closed
theorem c2103trl_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103trl.values = true := by
  decide +kernel
theorem c2103trr_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103trr.values = true := by
  decide +kernel
theorem c2103tr_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 765363470) c2103trl c2103trr (by decide +kernel) c2103trl_closed c2103trr_closed
theorem c2103t_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1484583279273) c2103tl c2103tr (by decide +kernel) c2103tl_closed c2103tr_closed
noncomputable def c2103 : VerifiedNonhalting4 := ⟨c2103M,
  GhostNGram.check_neverHalts c2103M c2103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2103t_closed)⟩
noncomputable def c2104M : Machine 4 := unpackMachine4 393013597
noncomputable def c2104tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333f0cf3c303f0c33ccfcc0033c03cf3333000cc033300f0c000300c0c33030cf0c03f30
noncomputable def c2104tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0d33034c30d33fc4ccf130fc4c00d303c4cf31003c4cc3133ff0c03130cc40cf1
noncomputable def c2104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c2104tll c2104tlr
noncomputable def c2104trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf038300ecc03b33f2cc3cb3cf2cffcb3332cc0cb3c3230f34c0cd03334cccd33f373f32
noncomputable def c2104trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fc3ccf0c3fc3cf30c0cc30f30c33c3ccf3b30cecf3383f0e0cc3b330ecfc3b3fce
noncomputable def c2104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211982) c2104trl c2104trr
noncomputable def c2104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c2104tl c2104tr
noncomputable def c2104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2104t⟩
theorem c2104tll_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104tll.values = true := by
  decide +kernel
theorem c2104tlr_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104tlr.values = true := by
  decide +kernel
theorem c2104tl_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c2104tll c2104tlr (by decide +kernel) c2104tll_closed c2104tlr_closed
theorem c2104trl_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104trl.values = true := by
  decide +kernel
theorem c2104trr_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104trr.values = true := by
  decide +kernel
theorem c2104tr_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211982) c2104trl c2104trr (by decide +kernel) c2104trl_closed c2104trr_closed
theorem c2104t_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c2104tl c2104tr (by decide +kernel) c2104tl_closed c2104tr_closed
noncomputable def c2104 : VerifiedNonhalting4 := ⟨c2104M,
  GhostNGram.check_neverHalts c2104M c2104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2104t_closed)⟩
noncomputable def c2105M : Machine 4 := unpackMachine4 393029597
noncomputable def c2105tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc3133ff0c031333f0c0fc033f0c3fc33cf0c33c03cf00f30000c0033000cf000fc
noncomputable def c2105tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcd33334c3cd33c34cc0d30c34c0cd33fc4ccf130fc4c0f133cc400f1033c4c00d
noncomputable def c2105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c2105tll c2105tlr
noncomputable def c2105trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c0ecc0383c0ecffcb3cf2ccfc8300ecfccb33320fccb3c32cc0c83c320cccb30f2
noncomputable def c2105trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fc3ccf0c3fc300f0c3cc3cf30c33c3cff3b3cceccf3b3f0eccc383f0ecc3380cc3
noncomputable def c2105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c2105trl c2105trr
noncomputable def c2105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2105tl c2105tr
noncomputable def c2105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2105t⟩
theorem c2105tll_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tll.values = true := by
  decide +kernel
theorem c2105tlr_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tlr.values = true := by
  decide +kernel
theorem c2105tl_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c2105tll c2105tlr (by decide +kernel) c2105tll_closed c2105tlr_closed
theorem c2105trl_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105trl.values = true := by
  decide +kernel
theorem c2105trr_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105trr.values = true := by
  decide +kernel
theorem c2105tr_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c2105trl c2105trr (by decide +kernel) c2105trl_closed c2105trr_closed
theorem c2105t_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2105tl c2105tr (by decide +kernel) c2105tl_closed c2105tr_closed
noncomputable def c2105 : VerifiedNonhalting4 := ⟨c2105M,
  GhostNGram.check_neverHalts c2105M c2105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2105t_closed)⟩
noncomputable def c2106M : Machine 4 := unpackMachine4 393037597
noncomputable def c2106tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf0cc3c00cf0c03c000c00330000f00c3c
noncomputable def c2106tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc4c031330c4c3fc33cf0c0fc333f0cffc
noncomputable def c2106tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3900) c2106tlll c2106tllr
noncomputable def c2106tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33034cff130034ccf1003c4c0f1033c4c3f1
noncomputable def c2106tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccccb3032cf0c8c3cd33c34c0cd33334cfcd
noncomputable def c2106tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c2106tlrl c2106tlrr
noncomputable def c2106tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c2106tll c2106tlr
noncomputable def c2106trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf03b300e0f03b3ff2cc3cb3cf2ccfc8300e
noncomputable def c2106trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f33cecff3b30ceccc383f0ecfc3b3cce
noncomputable def c2106trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c2106trll c2106trlr
noncomputable def c2106trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff0f33c30ff0f3cc30330c3cc30cf0c30c3cfc0c00c3ccc0c3c03cf00c33030fc0f30c3
noncomputable def c2106tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c2106trl c2106trr
noncomputable def c2106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c2106tl c2106tr
noncomputable def c2106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2106t⟩
theorem c2106tlll_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tlll.values = true := by
  decide +kernel
theorem c2106tllr_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tllr.values = true := by
  decide +kernel
theorem c2106tll_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3900) c2106tlll c2106tllr (by decide +kernel) c2106tlll_closed c2106tllr_closed
theorem c2106tlrl_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tlrl.values = true := by
  decide +kernel
theorem c2106tlrr_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tlrr.values = true := by
  decide +kernel
theorem c2106tlr_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c2106tlrl c2106tlrr (by decide +kernel) c2106tlrl_closed c2106tlrr_closed
theorem c2106tl_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c2106tll c2106tlr (by decide +kernel) c2106tll_closed c2106tlr_closed
theorem c2106trll_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106trll.values = true := by
  decide +kernel
theorem c2106trlr_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106trlr.values = true := by
  decide +kernel
theorem c2106trl_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c2106trll c2106trlr (by decide +kernel) c2106trll_closed c2106trlr_closed
theorem c2106trr_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106trr.values = true := by
  decide +kernel
theorem c2106tr_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c2106trl c2106trr (by decide +kernel) c2106trl_closed c2106trr_closed
theorem c2106t_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c2106tl c2106tr (by decide +kernel) c2106tl_closed c2106tr_closed
noncomputable def c2106 : VerifiedNonhalting4 := ⟨c2106M,
  GhostNGram.check_neverHalts c2106M c2106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2106t_closed)⟩
noncomputable def c2107M : Machine 4 := unpackMachine4 393069597
noncomputable def c2107tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031003c4c0fc30ff0cffc30cf00f3c000c0033000cf0cf3c
noncomputable def c2107tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff4cf3d303f4ccfd33fc4c03d033c4ccf130fc4c33d
noncomputable def c2107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c2107tll c2107tlr
noncomputable def c2107trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0ecfc3b300e0cc3b330eccfcb3ff2cc0cb30f2cf3c8300e
noncomputable def c2107trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff0c33c3ccf0c3fc30330c3cc3cf33b33cecff3b3cc3
noncomputable def c2107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c2107trl c2107trr
noncomputable def c2107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2107tl c2107tr
noncomputable def c2107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2107t⟩
theorem c2107tll_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107tll.values = true := by
  decide +kernel
theorem c2107tlr_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107tlr.values = true := by
  decide +kernel
theorem c2107tl_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c2107tll c2107tlr (by decide +kernel) c2107tll_closed c2107tlr_closed
theorem c2107trl_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107trl.values = true := by
  decide +kernel
theorem c2107trr_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107trr.values = true := by
  decide +kernel
theorem c2107tr_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c2107trl c2107trr (by decide +kernel) c2107trl_closed c2107trr_closed
theorem c2107t_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2107tl c2107tr (by decide +kernel) c2107tl_closed c2107tr_closed
noncomputable def c2107 : VerifiedNonhalting4 := ⟨c2107M,
  GhostNGram.check_neverHalts c2107M c2107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2107t_closed)⟩
noncomputable def c2108M : Machine 4 := unpackMachine4 393077597
noncomputable def c2108tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f00f3c33cf0033c000c00330300f0c33c
noncomputable def c2108tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cf4c03d30cf4ccf1003c4c0f1033c4c3f1
noncomputable def c2108tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c2108tll c2108tlr
noncomputable def c2108tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf0f3cc30cf0c0cc30c30f30c30f30f3ccecfc3b30ceccc38300ecc038330e0fc3b3003
noncomputable def c2108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2108tl c2108tr
noncomputable def c2108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2108t⟩
theorem c2108tll_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108tll.values = true := by
  decide +kernel
theorem c2108tlr_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108tlr.values = true := by
  decide +kernel
theorem c2108tl_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c2108tll c2108tlr (by decide +kernel) c2108tll_closed c2108tlr_closed
theorem c2108tr_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108tr.values = true := by
  decide +kernel
theorem c2108t_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2108tl c2108tr (by decide +kernel) c2108tl_closed c2108tr_closed
noncomputable def c2108 : VerifiedNonhalting4 := ⟨c2108M,
  GhostNGram.check_neverHalts c2108M c2108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2108t_closed)⟩
noncomputable def c2109M : Machine 4 := unpackMachine4 393093597
noncomputable def c2109tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc0033cccfc00ff00ffc03cf0cf3c030f0000c00330cc3c033f0
noncomputable def c2109tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33fc4c03d333c4c3f103fc400f1303c4c0fc03cf0cf3c300c40cf1
noncomputable def c2109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c2109tll c2109tlr
noncomputable def c2109trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3b330ecc0c8300ecc038c3fd03ff4ccfd33cf4c0fd00ff4cffd
noncomputable def c2109trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0f33c30330c3cc3cf30f33ce0ff3b3ccecfc3b30ce0cf3b3fce
noncomputable def c2109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c2109trl c2109trr
noncomputable def c2109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c2109tl c2109tr
noncomputable def c2109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2109t⟩
theorem c2109tll_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tll.values = true := by
  decide +kernel
theorem c2109tlr_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tlr.values = true := by
  decide +kernel
theorem c2109tl_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c2109tll c2109tlr (by decide +kernel) c2109tll_closed c2109tlr_closed
theorem c2109trl_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109trl.values = true := by
  decide +kernel
theorem c2109trr_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109trr.values = true := by
  decide +kernel
theorem c2109tr_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c2109trl c2109trr (by decide +kernel) c2109trl_closed c2109trr_closed
theorem c2109t_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c2109tl c2109tr (by decide +kernel) c2109tl_closed c2109tr_closed
noncomputable def c2109 : VerifiedNonhalting4 := ⟨c2109M,
  GhostNGram.check_neverHalts c2109M c2109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2109t_closed)⟩
noncomputable def c2110M : Machine 4 := unpackMachine4 393109597
noncomputable def c2110tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcffc300c4c3fc303f003fc03ff0c33c03cf00f30000c0033000cf0cf3c
noncomputable def c2110tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff4cffd33cf4c0fd333f4cff1300f4ccf1303c40cf130fc4c33d
noncomputable def c2110tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2110tll c2110tlr
noncomputable def c2110trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3330e0fc3b300ecffc8300e0cc3833f2ccfc83cf20c3cb30f2cf3c83ff2
noncomputable def c2110trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0f3fc30cf0f33c303f0c0cc30f30f33cecc33b3ccecff3b3cc3
noncomputable def c2110tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c2110trl c2110trr
noncomputable def c2110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2110tl c2110tr
noncomputable def c2110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2110t⟩
theorem c2110tll_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tll.values = true := by
  decide +kernel
theorem c2110tlr_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tlr.values = true := by
  decide +kernel
theorem c2110tl_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2110tll c2110tlr (by decide +kernel) c2110tll_closed c2110tlr_closed
theorem c2110trl_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110trl.values = true := by
  decide +kernel
theorem c2110trr_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110trr.values = true := by
  decide +kernel
theorem c2110tr_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c2110trl c2110trr (by decide +kernel) c2110trl_closed c2110trr_closed
theorem c2110t_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2110tl c2110tr (by decide +kernel) c2110tl_closed c2110tr_closed
noncomputable def c2110 : VerifiedNonhalting4 := ⟨c2110M,
  GhostNGram.check_neverHalts c2110M c2110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2110t_closed)⟩
noncomputable def c2111M : Machine 4 := unpackMachine4 393117597
noncomputable def c2111tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cf4c03d30cf4ccf1303c40cf130fc4c03133cf0c0fc30cf0003000cc0033c03cf000f1
noncomputable def c2111tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333c3cf30c33c30330c30c3cc30c3cc3cc3383f0ecfc38330e0c03b300eccc3b3cce
noncomputable def c2111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2111tl c2111tr
noncomputable def c2111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2111t⟩
theorem c2111tl_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tl.values = true := by
  decide +kernel
theorem c2111tr_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tr.values = true := by
  decide +kernel
theorem c2111t_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2111tl c2111tr (by decide +kernel) c2111tl_closed c2111tr_closed
noncomputable def c2111 : VerifiedNonhalting4 := ⟨c2111M,
  GhostNGram.check_neverHalts c2111M c2111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2111t_closed)⟩
noncomputable def c2112M : Machine 4 := unpackMachine4 456989597
noncomputable def c2112tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4494000247512a80f1aa1955000024740003731281000076d9c56b54000091d01500000a06b5400078c84494001e3200001db98b80000000060005400076949550001e3200000003281
noncomputable def c2112tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1c03b736800280edb23ad6a001d11912a8007446956a001d1180029db9446000a000103aa89000038292a40000e0805400ed965ad6a03c6a84a8900f1aa92a0a0000e08a890007536
noncomputable def c2112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2566915037857) c2112tl c2112tr
noncomputable def c2112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b7203b40038000), (unpackWindows 10 3 5 0x2b5acab544aa544912556a8955002a00028000), c2112t⟩
theorem c2112tl_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112tl.values = true := by
  decide +kernel
theorem c2112tr_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112tr.values = true := by
  decide +kernel
theorem c2112t_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2566915037857) c2112tl c2112tr (by decide +kernel) c2112tl_closed c2112tr_closed
noncomputable def c2112 : VerifiedNonhalting4 := ⟨c2112M,
  GhostNGram.check_neverHalts c2112M c2112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2112t_closed)⟩
noncomputable def c2113M : Machine 4 := unpackMachine4 456997597
noncomputable def c2113t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0c0fc30c03833f20ffc803c303c340f31003c40ffc000c0c0fc300c73032
noncomputable def c2113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2113t⟩
theorem c2113t_closed : every (GhostNGram.checkLocal c2113M c2113S 2) c2113t.values = true := by
  decide +kernel
noncomputable def c2113 : VerifiedNonhalting4 := ⟨c2113M,
  GhostNGram.check_neverHalts c2113M c2113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2113t_closed)⟩
noncomputable def c2114M : Machine 4 := unpackMachine4 457013597
noncomputable def c2114tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1300c4cc3133cc4ccfc000c00c30303f0cffc
noncomputable def c2114tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc30c0383c0e0cf0f33f2cc0cb3c32cfccb3ff2
noncomputable def c2114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c2114tl c2114tr
noncomputable def c2114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2114t⟩
theorem c2114tl_closed : every (GhostNGram.checkLocal c2114M c2114S 2) c2114tl.values = true := by
  decide +kernel
theorem c2114tr_closed : every (GhostNGram.checkLocal c2114M c2114S 2) c2114tr.values = true := by
  decide +kernel
theorem c2114t_closed : every (GhostNGram.checkLocal c2114M c2114S 2) c2114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c2114tl c2114tr (by decide +kernel) c2114tl_closed c2114tr_closed
noncomputable def c2114 : VerifiedNonhalting4 := ⟨c2114M,
  GhostNGram.check_neverHalts c2114M c2114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2114t_closed)⟩
noncomputable def c2115M : Machine 4 := unpackMachine4 457021597
noncomputable def c2115tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c40c3103cc40ffc000c0c0fc033f0c031
noncomputable def c2115tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c03c30cf0c3ff2cc0c83f320cfc8300e
noncomputable def c2115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c2115tl c2115tr
noncomputable def c2115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2115t⟩
theorem c2115tl_closed : every (GhostNGram.checkLocal c2115M c2115S 2) c2115tl.values = true := by
  decide +kernel
theorem c2115tr_closed : every (GhostNGram.checkLocal c2115M c2115S 2) c2115tr.values = true := by
  decide +kernel
theorem c2115t_closed : every (GhostNGram.checkLocal c2115M c2115S 2) c2115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c2115tl c2115tr (by decide +kernel) c2115tl_closed c2115tr_closed
noncomputable def c2115 : VerifiedNonhalting4 := ⟨c2115M,
  GhostNGram.check_neverHalts c2115M c2115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2115t_closed)⟩
noncomputable def c2116M : Machine 4 := unpackMachine4 457029597
noncomputable def c2116tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c40ffc33ff0c0fc000c000f0003f0ccfc
noncomputable def c2116tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c34cc0d03c3403f103cc4cf31003c4c00d
noncomputable def c2116tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c2116tll c2116tlr
noncomputable def c2116trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc833f2ccfcb3c32cc0c80c320f0cb3f32
noncomputable def c2116trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0c33c303f0c3cce0c0383c0e0c33803c3
noncomputable def c2116tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c2116trl c2116trr
noncomputable def c2116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2116tl c2116tr
noncomputable def c2116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2116t⟩
theorem c2116tll_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tll.values = true := by
  decide +kernel
theorem c2116tlr_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tlr.values = true := by
  decide +kernel
theorem c2116tl_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c2116tll c2116tlr (by decide +kernel) c2116tll_closed c2116tlr_closed
theorem c2116trl_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116trl.values = true := by
  decide +kernel
theorem c2116trr_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116trr.values = true := by
  decide +kernel
theorem c2116tr_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c2116trl c2116trr (by decide +kernel) c2116trl_closed c2116trr_closed
theorem c2116t_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2116tl c2116tr (by decide +kernel) c2116tl_closed c2116tr_closed
noncomputable def c2116 : VerifiedNonhalting4 := ⟨c2116M,
  GhostNGram.check_neverHalts c2116M c2116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2116t_closed)⟩
noncomputable def c2117M : Machine 4 := unpackMachine4 457037597
noncomputable def c2117tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c34303233cc4cc3103cc400f1000c40ffc33ff0c0fc000c000fc333f0c031
noncomputable def c2117tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0c3fc300f0c3c0e0300c33c3cffcb33f20ffcb3f320f0cb3c320cfc8300e
noncomputable def c2117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2117tl c2117tr
noncomputable def c2117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2117t⟩
theorem c2117tl_closed : every (GhostNGram.checkLocal c2117M c2117S 2) c2117tl.values = true := by
  decide +kernel
theorem c2117tr_closed : every (GhostNGram.checkLocal c2117M c2117S 2) c2117tr.values = true := by
  decide +kernel
theorem c2117t_closed : every (GhostNGram.checkLocal c2117M c2117S 2) c2117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2117tl c2117tr (by decide +kernel) c2117tl_closed c2117tr_closed
noncomputable def c2117 : VerifiedNonhalting4 := ⟨c2117M,
  GhostNGram.check_neverHalts c2117M c2117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2117t_closed)⟩
noncomputable def c2118M : Machine 4 := unpackMachine4 457069597
noncomputable def c2118t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c303f0c3ff2cc0c833f20c0380f31003c40ffc000c0c0fc300c40f3d
noncomputable def c2118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2118t⟩
theorem c2118t_closed : every (GhostNGram.checkLocal c2118M c2118S 2) c2118t.values = true := by
  decide +kernel
noncomputable def c2118 : VerifiedNonhalting4 := ⟨c2118M,
  GhostNGram.check_neverHalts c2118M c2118S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2118t_closed)⟩
noncomputable def c2119M : Machine 4 := unpackMachine4 457077597
noncomputable def c2119t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0f30320c03800f1000c0c0fc300c40f3d
noncomputable def c2119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2119t⟩
theorem c2119t_closed : every (GhostNGram.checkLocal c2119M c2119S 2) c2119t.values = true := by
  decide +kernel
noncomputable def c2119 : VerifiedNonhalting4 := ⟨c2119M,
  GhostNGram.check_neverHalts c2119M c2119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2119t_closed)⟩
noncomputable def c2120M : Machine 4 := unpackMachine4 457093597
noncomputable def c2120tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300f40f3d00fc4c031003c40ff10ffc033f003fc00cf0000c030f00f3c0c0fc
noncomputable def c2120tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fce0cf0c3cce0c03830ce0cf380ffd33ff403fd303f4ccfd30ff73032
noncomputable def c2120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c2120tl c2120tr
noncomputable def c2120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2120t⟩
theorem c2120tl_closed : every (GhostNGram.checkLocal c2120M c2120S 2) c2120tl.values = true := by
  decide +kernel
theorem c2120tr_closed : every (GhostNGram.checkLocal c2120M c2120S 2) c2120tr.values = true := by
  decide +kernel
theorem c2120t_closed : every (GhostNGram.checkLocal c2120M c2120S 2) c2120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c2120tl c2120tr (by decide +kernel) c2120tl_closed c2120tr_closed
noncomputable def c2120 : VerifiedNonhalting4 := ⟨c2120M,
  GhostNGram.check_neverHalts c2120M c2120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2120t_closed)⟩
noncomputable def c2121M : Machine 4 := unpackMachine4 457101597
noncomputable def c2121tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f1033c430f1cc3c4f0f1300c7c031000c0c0fcf03f000f1
noncomputable def c2121tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc433f1ccfc4f3f100fc4c3f1cf3c4fcf1ff3c7c3f1
noncomputable def c2121tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c2121tlll c2121tllr
noncomputable def c2121tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cf4c03df00f40f3dcffc4fff133fc7cff10ffc7fff1
noncomputable def c2121tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f40cfd333f7ccfdffcf4c0fd0fcf73f3d3fcf7c0fd
noncomputable def c2121tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249661) c2121tlrl c2121tlrr
noncomputable def c2121tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2121tll c2121tlr
noncomputable def c2121trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff733fd3cff7f3fd30ff7c3fd3f3f7fcfd00ff433fd
noncomputable def c2121trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc38300e3c03bf00e3fff7fffdf3ff43ffdcfff73032
noncomputable def c2121trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2121trll c2121trlr
noncomputable def c2121trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3b3cce3f33bfcce3c33bf0ceffc3830cecc3383cce
noncomputable def c2121trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf0c33c3ccf0cf3c3cff38ffce3cf3bf3ce0ff3bffce
noncomputable def c2121trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c2121trrl c2121trrr
noncomputable def c2121tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65294) c2121trl c2121trr
noncomputable def c2121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212221) c2121tl c2121tr
noncomputable def c2121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 7 3 2 0x3f3f30fc300), c2121t⟩
theorem c2121tlll_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121tlll.values = true := by
  decide +kernel
theorem c2121tllr_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121tllr.values = true := by
  decide +kernel
theorem c2121tll_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c2121tlll c2121tllr (by decide +kernel) c2121tlll_closed c2121tllr_closed
theorem c2121tlrl_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121tlrl.values = true := by
  decide +kernel
theorem c2121tlrr_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121tlrr.values = true := by
  decide +kernel
theorem c2121tlr_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249661) c2121tlrl c2121tlrr (by decide +kernel) c2121tlrl_closed c2121tlrr_closed
theorem c2121tl_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2121tll c2121tlr (by decide +kernel) c2121tll_closed c2121tlr_closed
theorem c2121trll_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121trll.values = true := by
  decide +kernel
theorem c2121trlr_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121trlr.values = true := by
  decide +kernel
theorem c2121trl_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2121trll c2121trlr (by decide +kernel) c2121trll_closed c2121trlr_closed
theorem c2121trrl_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121trrl.values = true := by
  decide +kernel
theorem c2121trrr_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121trrr.values = true := by
  decide +kernel
theorem c2121trr_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c2121trrl c2121trrr (by decide +kernel) c2121trrl_closed c2121trrr_closed
theorem c2121tr_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65294) c2121trl c2121trr (by decide +kernel) c2121trl_closed c2121trr_closed
theorem c2121t_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212221) c2121tl c2121tr (by decide +kernel) c2121tl_closed c2121tr_closed
noncomputable def c2121 : VerifiedNonhalting4 := ⟨c2121M,
  GhostNGram.check_neverHalts c2121M c2121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2121t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
