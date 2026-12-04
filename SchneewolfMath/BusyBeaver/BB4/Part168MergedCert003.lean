import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c2122M : Machine 4 := unpackMachine4 457109597
noncomputable def c2122tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd333f400f103fc40f3d03ff0c031000c003f0303f00f31
noncomputable def c2122tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c33ce0ff3833c30cfc83ff233ff73032033c8300e
noncomputable def c2122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2122tl c2122tr
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2122t⟩
theorem c2122tl_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tl.values = true := by
  decide +kernel
theorem c2122tr_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tr.values = true := by
  decide +kernel
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2122tl c2122tr (by decide +kernel) c2122tl_closed c2122tr_closed
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 457117597
noncomputable def c2123tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3d00cc40f31003c40ffc000c0c0fc00ff0c031
noncomputable def c2123tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c0cc30cf0c3ff20c3c83cf20cfc8300e
noncomputable def c2123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2123tl c2123tr
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2123t⟩
theorem c2123tl_closed : every (GhostNGram.checkLocal c2123M c2123S 2) c2123tl.values = true := by
  decide +kernel
theorem c2123tr_closed : every (GhostNGram.checkLocal c2123M c2123S 2) c2123tr.values = true := by
  decide +kernel
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 2) c2123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2123tl c2123tr (by decide +kernel) c2123tl_closed c2123tr_closed
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 520973597
noncomputable def c2124tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f1c03c4c0f100fc4c031000c30030303f000f1
noncomputable def c2124tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c333c3830ce0cf0c0f0ecc0c8300ecc03b0f0e
noncomputable def c2124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c2124tl c2124tr
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c2124t⟩
theorem c2124tl_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124tl.values = true := by
  decide +kernel
theorem c2124tr_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124tr.values = true := by
  decide +kernel
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c2124tl c2124tr (by decide +kernel) c2124tl_closed c2124tr_closed
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 520981597
noncomputable def c2125tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810000838ca0405500002812aa8f95dfb36ca3e577ecdb280000a076ca00077940000f95de500003f07180000000006000003d071800154001de500083e577ec
noncomputable def c2125tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2aa92bbf784aa28000382a6d877ca9769b65df2a5d002003bf784aaa4aefda1db2803bf7240555de8a1d86d800028769b60000a1d015577e28776ca4aefdc9
noncomputable def c2125tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 101593729) c2125tll c2125tlr
noncomputable def c2125trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x43777caec954dddf2bb2043677caec954d9df2bb2653677caec8002bf0750e000077e2058002800050e000177a0e080005df8382000af41d438002ddf2baa
noncomputable def c2125trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x86d92bbe54e9b64aef95386d803be54e9b600ef95301552bbe54c0004aef403000a03bf0ad54dbe5763e0436001d8f994d800763e6536f95d8f80004aefc43
noncomputable def c2125tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1738889178034) c2125trl c2125trr
noncomputable def c2125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1735837877122) c2125tl c2125tr
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x177e1f2bddf23be52bbc077dde87e0ef41c0038000), (unpackWindows 11 3 5 0xca6d54d821bdb285550008536c86d802a80028000), c2125t⟩
theorem c2125tll_closed : every (GhostNGram.checkLocal c2125M c2125S 2) c2125tll.values = true := by
  decide +kernel
theorem c2125tlr_closed : every (GhostNGram.checkLocal c2125M c2125S 2) c2125tlr.values = true := by
  decide +kernel
theorem c2125tl_closed : every (GhostNGram.checkLocal c2125M c2125S 2) c2125tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 101593729) c2125tll c2125tlr (by decide +kernel) c2125tll_closed c2125tlr_closed
theorem c2125trl_closed : every (GhostNGram.checkLocal c2125M c2125S 2) c2125trl.values = true := by
  decide +kernel
theorem c2125trr_closed : every (GhostNGram.checkLocal c2125M c2125S 2) c2125trr.values = true := by
  decide +kernel
theorem c2125tr_closed : every (GhostNGram.checkLocal c2125M c2125S 2) c2125tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1738889178034) c2125trl c2125trr (by decide +kernel) c2125trl_closed c2125trr_closed
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 2) c2125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1735837877122) c2125tl c2125tr (by decide +kernel) c2125tl_closed c2125tr_closed
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 520989597
noncomputable def c2126tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f1300c400f1c03c4c0fc000c0c0f0f03c3c0fc
noncomputable def c2126tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0037f3f13003733f130fc7c3f10cfc4f3f1
noncomputable def c2126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c2126tll c2126tlr
noncomputable def c2126trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0ef3c383f0ecfc3b0f0ecc0c8300e03c38cf0e
noncomputable def c2126trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0f33c33cf0ff0ce0c33b30ce3c33833c3
noncomputable def c2126tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261902) c2126trl c2126trr
noncomputable def c2126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c2126tl c2126tr
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2126t⟩
theorem c2126tll_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126tll.values = true := by
  decide +kernel
theorem c2126tlr_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126tlr.values = true := by
  decide +kernel
theorem c2126tl_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c2126tll c2126tlr (by decide +kernel) c2126tll_closed c2126tlr_closed
theorem c2126trl_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126trl.values = true := by
  decide +kernel
theorem c2126trr_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126trr.values = true := by
  decide +kernel
theorem c2126tr_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261902) c2126trl c2126trr (by decide +kernel) c2126trl_closed c2126trr_closed
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c2126tl c2126tr (by decide +kernel) c2126tl_closed c2126tr_closed
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 521013597
noncomputable def c2127tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5400002810000000ca04b9452eebc0ce514bbaf0113400076cc443a0052ea000052eebc0000000006000540007694043a0052ea005452eebc0
noncomputable def c2127tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2003b7ba4b9402979b9ce500a5e6e513400009d12e73775f28739cddd7ca187540002874002ddd7ca10173775f28405402979b9
noncomputable def c2127tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98398849) c2127tll c2127tlr
noncomputable def c2127trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x110e8007536015076ea138002800040e000076ea05810e8007536ca200a5ddd4a828000382ca2003b7ba400802977752a200a5ddd66898000382
noncomputable def c2127trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca2603b748f289801445e000a03b748ca8980edd232e734bb917b39cd2ee45ece5076ea138002d2ee45e01734bb9178a89801445e
noncomputable def c2127tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 795673864270) c2127trl c2127trr
noncomputable def c2127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723702963945) c2127tl c2127tr
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x14b8014a5dc03b40038000), (unpackWindows 16 3 5 0x443a087739c97390173944ca89e5102a200043394172844d002a00028000), c2127t⟩
theorem c2127tll_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127tll.values = true := by
  decide +kernel
theorem c2127tlr_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127tlr.values = true := by
  decide +kernel
theorem c2127tl_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98398849) c2127tll c2127tlr (by decide +kernel) c2127tll_closed c2127tlr_closed
theorem c2127trl_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127trl.values = true := by
  decide +kernel
theorem c2127trr_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127trr.values = true := by
  decide +kernel
theorem c2127tr_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 795673864270) c2127trl c2127trr (by decide +kernel) c2127trl_closed c2127trr_closed
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723702963945) c2127tl c2127tr (by decide +kernel) c2127tl_closed c2127tr_closed
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 521029597
noncomputable def c2128tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3130cc4c3fc33ff0c031303f00cfc000c00cf0003f0ccfc
noncomputable def c2128tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cd33f34cf0d30334cccd30034cc0d003c403f103fc4c30d
noncomputable def c2128tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c2128tll c2128tlr
noncomputable def c2128trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf2ccfc83f32cfccb30f20cccb3332cc0c83c32cf0c80f32
noncomputable def c2128trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0c3fce00f0c33c30c3383cce0c0383c0e03c3833ce
noncomputable def c2128tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c2128trl c2128trr
noncomputable def c2128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2128tl c2128tr
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2128t⟩
theorem c2128tll_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128tll.values = true := by
  decide +kernel
theorem c2128tlr_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128tlr.values = true := by
  decide +kernel
theorem c2128tl_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c2128tll c2128tlr (by decide +kernel) c2128tll_closed c2128tlr_closed
theorem c2128trl_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128trl.values = true := by
  decide +kernel
theorem c2128trr_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128trr.values = true := by
  decide +kernel
theorem c2128tr_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c2128trl c2128trr (by decide +kernel) c2128trl_closed c2128trr_closed
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2128tl c2128tr (by decide +kernel) c2128tl_closed c2128tr_closed
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
noncomputable def c2129M : Machine 4 := unpackMachine4 521037597
noncomputable def c2129tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x331030c4cc31000c40ffc33ff0c03100ff00cfc333f000fc000c00cf0303f0c3fc
noncomputable def c2129tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3303233f34303233334cf0d30334c3cd330340ff13003400f103cc4cf3100fc4c30d
noncomputable def c2129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c2129tll c2129tlr
noncomputable def c2129trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xe0ffcb3ff20cfc83cf2cf3cb33f20c3c83f32cfccb3332cf0c8333203ccb30f2
noncomputable def c2129trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fc30cf0c0fc30fc0c3c030cc0c03c30ff383cce0cf380f0e030383c0e0c3383003
noncomputable def c2129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2129trl c2129trr
noncomputable def c2129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c2129tl c2129tr
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2129t⟩
theorem c2129tll_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129tll.values = true := by
  decide +kernel
theorem c2129tlr_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129tlr.values = true := by
  decide +kernel
theorem c2129tl_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c2129tll c2129tlr (by decide +kernel) c2129tll_closed c2129tlr_closed
theorem c2129trl_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129trl.values = true := by
  decide +kernel
theorem c2129trr_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129trr.values = true := by
  decide +kernel
theorem c2129tr_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2129trl c2129trr (by decide +kernel) c2129trl_closed c2129trr_closed
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c2129tl c2129tr (by decide +kernel) c2129tl_closed c2129tr_closed
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
noncomputable def c2130M : Machine 4 := unpackMachine4 521069597
noncomputable def c2130t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ce0cf0f30320c0380f0e003c403f1000c0c0fc300c4c03d
noncomputable def c2130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2130t⟩
theorem c2130t_closed : every (GhostNGram.checkLocal c2130M c2130S 2) c2130t.values = true := by
  decide +kernel
noncomputable def c2130 : VerifiedNonhalting4 := ⟨c2130M,
  GhostNGram.check_neverHalts c2130M c2130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2130t_closed)⟩
noncomputable def c2131M : Machine 4 := unpackMachine4 521077597
noncomputable def c2131tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2aa4fc5dfb36c900077ec0020fc5dfb00550007794000000006000003d071800000fc1c6000003f17794
noncomputable def c2131tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15477e2a765b60000a9d015577a2a7400060e328101540000a0400000032810000838ca061b60000a9d
noncomputable def c2131tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3764873426924) c2131tlll c2131tllr
noncomputable def c2131tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x77e2058002bd0750e000afc1d4380005df838264b60000e080005de8382000a000143b6c962efdf1db2403bf7c4aa962efdf1002003bf7876c90000da196d877e2b765b65df8add2aa403bf7c4aa28000382
noncomputable def c2131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22915549853) c2131tll c2131tlr
noncomputable def c2131trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x96d877f25580551dfc95686d877f255a1b6000895654b6fc5d8f992dbf1763e96d8002255952d800763e64b777e2ec810d800763e043777e2ec810d9df8bb254b677e2ec992d9df8bb254b777e2ec992d800763e
noncomputable def c2131trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xdb2b8bbf98f6ca80efe632aab8bbf98e5b662efc4b01558bbf12e1b662efc4b2aaa03bf98e1b600efc4b000a03bf0ac00062efc4300018bbd00e1b65dfc95696d977f255b6ca80004032aab8bbf88e5b600efc4b
noncomputable def c2131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22915565910) c2131trl c2131trr
noncomputable def c2131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 769625002) c2131tl c2131tr
noncomputable def c2131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2efc1df87e2f8bbc077dde87e0ef41c0038000), (unpackWindows 11 3 5 0xc96d52d821bdb2455480084b6c86d802a80028000), c2131t⟩
theorem c2131tlll_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131tlll.values = true := by
  decide +kernel
theorem c2131tllr_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131tllr.values = true := by
  decide +kernel
theorem c2131tll_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3764873426924) c2131tlll c2131tllr (by decide +kernel) c2131tlll_closed c2131tllr_closed
theorem c2131tlr_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131tlr.values = true := by
  decide +kernel
theorem c2131tl_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22915549853) c2131tll c2131tlr (by decide +kernel) c2131tll_closed c2131tlr_closed
theorem c2131trl_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131trl.values = true := by
  decide +kernel
theorem c2131trr_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131trr.values = true := by
  decide +kernel
theorem c2131tr_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22915565910) c2131trl c2131trr (by decide +kernel) c2131trl_closed c2131trr_closed
theorem c2131t_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 769625002) c2131tl c2131tr (by decide +kernel) c2131tl_closed c2131tr_closed
noncomputable def c2131 : VerifiedNonhalting4 := ⟨c2131M,
  GhostNGram.check_neverHalts c2131M c2131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2131t_closed)⟩
noncomputable def c2132M : Machine 4 := unpackMachine4 521093597
noncomputable def c2132tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff1300f4c031003c403f103fc03ff0000c030f00cfc0c0fc
noncomputable def c2132tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fce0cf0c0f0e0c33833ce33ff7303200ff4c3fd03ff4300e
noncomputable def c2132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2132tl c2132tr
noncomputable def c2132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2132t⟩
theorem c2132tl_closed : every (GhostNGram.checkLocal c2132M c2132S 2) c2132tl.values = true := by
  decide +kernel
theorem c2132tr_closed : every (GhostNGram.checkLocal c2132M c2132S 2) c2132tr.values = true := by
  decide +kernel
theorem c2132t_closed : every (GhostNGram.checkLocal c2132M c2132S 2) c2132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2132tl c2132tr (by decide +kernel) c2132tl_closed c2132tr_closed
noncomputable def c2132 : VerifiedNonhalting4 := ⟨c2132M,
  GhostNGram.check_neverHalts c2132M c2132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2132t_closed)⟩
noncomputable def c2133M : Machine 4 := unpackMachine4 521101597
noncomputable def c2133tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3f1300f403f10c3c730f1c0fc7c031003c7c0fc000c0c0fc300c700f1
noncomputable def c2133tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333c33cf0f30cecfc3830ce0cf0ccf0ef3c380f0e0c038f00ec3c383f0e
noncomputable def c2133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2133tl c2133tr
noncomputable def c2133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c2133t⟩
theorem c2133tl_closed : every (GhostNGram.checkLocal c2133M c2133S 2) c2133tl.values = true := by
  decide +kernel
theorem c2133tr_closed : every (GhostNGram.checkLocal c2133M c2133S 2) c2133tr.values = true := by
  decide +kernel
theorem c2133t_closed : every (GhostNGram.checkLocal c2133M c2133S 2) c2133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2133tl c2133tr (by decide +kernel) c2133tl_closed c2133tr_closed
noncomputable def c2133 : VerifiedNonhalting4 := ⟨c2133M,
  GhostNGram.check_neverHalts c2133M c2133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2133t_closed)⟩
noncomputable def c2134M : Machine 4 := unpackMachine4 521109597
noncomputable def c2134tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333f4c3fd33cf40ff1300f4c0fd003c40ffc300c4c0fc000c00cf000ff003f1
noncomputable def c2134tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0c0fc30cf3830ce0f3383fce0c03833f20ffc830f2cc0c80f320f3c80f0e
noncomputable def c2134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2134tl c2134tr
noncomputable def c2134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2134t⟩
theorem c2134tl_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134tl.values = true := by
  decide +kernel
theorem c2134tr_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134tr.values = true := by
  decide +kernel
theorem c2134t_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2134tl c2134tr (by decide +kernel) c2134tl_closed c2134tr_closed
noncomputable def c2134 : VerifiedNonhalting4 := ⟨c2134M,
  GhostNGram.check_neverHalts c2134M c2134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2134t_closed)⟩
noncomputable def c2135M : Machine 4 := unpackMachine4 521117597
noncomputable def c2135t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c30cf0c0f0e0c038030e0c33803f1300f4c031000c0c0fc003c73032
noncomputable def c2135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2135t⟩
theorem c2135t_closed : every (GhostNGram.checkLocal c2135M c2135S 2) c2135t.values = true := by
  decide +kernel
noncomputable def c2135 : VerifiedNonhalting4 := ⟨c2135M,
  GhostNGram.check_neverHalts c2135M c2135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2135t_closed)⟩
noncomputable def c2136M : Machine 4 := unpackMachine4 8264965597
noncomputable def c2136tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1300c4cc3133cc4ccfc000c00c30303f0cffc
noncomputable def c2136tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f0f03833c30ff0f3ff2cf0cb3f32ccfc8300e
noncomputable def c2136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2136tl c2136tr
noncomputable def c2136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2136t⟩
theorem c2136tl_closed : every (GhostNGram.checkLocal c2136M c2136S 2) c2136tl.values = true := by
  decide +kernel
theorem c2136tr_closed : every (GhostNGram.checkLocal c2136M c2136S 2) c2136tr.values = true := by
  decide +kernel
theorem c2136t_closed : every (GhostNGram.checkLocal c2136M c2136S 2) c2136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2136tl c2136tr (by decide +kernel) c2136tl_closed c2136tr_closed
noncomputable def c2136 : VerifiedNonhalting4 := ⟨c2136M,
  GhostNGram.check_neverHalts c2136M c2136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2136t_closed)⟩
noncomputable def c2137M : Machine 4 := unpackMachine4 9544965597
noncomputable def c2137tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0cb3c32330c4cf31003c4cffc300c40cfc000c0c0fc333f00c31
noncomputable def c2137tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0c0f0f03c0c03c30cf0c3c0e0000f3ff2cfccb33f20c0380c03
noncomputable def c2137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c2137tl c2137tr
noncomputable def c2137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2137t⟩
theorem c2137tl_closed : every (GhostNGram.checkLocal c2137M c2137S 2) c2137tl.values = true := by
  decide +kernel
theorem c2137tr_closed : every (GhostNGram.checkLocal c2137M c2137S 2) c2137tr.values = true := by
  decide +kernel
theorem c2137t_closed : every (GhostNGram.checkLocal c2137M c2137S 2) c2137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c2137tl c2137tr (by decide +kernel) c2137tl_closed c2137tr_closed
noncomputable def c2137 : VerifiedNonhalting4 := ⟨c2137M,
  GhostNGram.check_neverHalts c2137M c2137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2137t_closed)⟩
noncomputable def c2138M : Machine 4 := unpackMachine4 17224965597
noncomputable def c2138tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0cb3f3233cc400f1cc0c8cffc300c4ccfc000c0c0fc03ff0cc31
noncomputable def c2138tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0c0f3f03c0c33c303f0c3c0e0000f3ff2ccfc83ff20c0380c03
noncomputable def c2138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2138tl c2138tr
noncomputable def c2138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2138t⟩
theorem c2138tl_closed : every (GhostNGram.checkLocal c2138M c2138S 2) c2138tl.values = true := by
  decide +kernel
theorem c2138tr_closed : every (GhostNGram.checkLocal c2138M c2138S 2) c2138tr.values = true := by
  decide +kernel
theorem c2138t_closed : every (GhostNGram.checkLocal c2138M c2138S 2) c2138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2138tl c2138tr (by decide +kernel) c2138tl_closed c2138tr_closed
noncomputable def c2138 : VerifiedNonhalting4 := ⟨c2138M,
  GhostNGram.check_neverHalts c2138M c2138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2138t_closed)⟩
noncomputable def c2139M : Machine 4 := unpackMachine4 776973597
noncomputable def c2139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1f0340f1c3c4cf103f30fc00c3030c0f3031
noncomputable def c2139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3f038cf3f334c32303bcf3
noncomputable def c2139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2139tl c2139tr
noncomputable def c2139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2139t⟩
theorem c2139tl_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139tl.values = true := by
  decide +kernel
theorem c2139tr_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139tr.values = true := by
  decide +kernel
theorem c2139t_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2139tl c2139tr (by decide +kernel) c2139tl_closed c2139tr_closed
noncomputable def c2139 : VerifiedNonhalting4 := ⟨c2139M,
  GhostNGram.check_neverHalts c2139M c2139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2139t_closed)⟩
noncomputable def c2140M : Machine 4 := unpackMachine4 776981597
noncomputable def c2140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fccc0ef334c320fcf00d03c70f100c403003f30fcc0c4ccd
noncomputable def c2140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2140t⟩
theorem c2140t_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140t.values = true := by
  decide +kernel
noncomputable def c2140 : VerifiedNonhalting4 := ⟨c2140M,
  GhostNGram.check_neverHalts c2140M c2140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2140t_closed)⟩
noncomputable def c2141M : Machine 4 := unpackMachine4 776989597
noncomputable def c2141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fccc0e30cb00e0fccccd03c70f100c403003f30fcc0c7ccd
noncomputable def c2141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2141t⟩
theorem c2141t_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141t.values = true := by
  decide +kernel
noncomputable def c2141 : VerifiedNonhalting4 := ⟨c2141M,
  GhostNGram.check_neverHalts c2141M c2141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2141t_closed)⟩
noncomputable def c2142M : Machine 4 := unpackMachine4 777021597
noncomputable def c2142tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c4cffc000c4c031033f0ccfc000c000fc303f0c3fc
noncomputable def c2142tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cd0cc343f0d0c3340c0d30cc4cf31003c4030d
noncomputable def c2142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c2142tll c2142tlr
noncomputable def c2142trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccb3c320cccb33320c0cb30323f334f3cd3ff343c32
noncomputable def c2142trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff30f03803f30cfcf3ff2cc3cb3cf2ccfc8300e
noncomputable def c2142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c2142trl c2142trr
noncomputable def c2142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c2142tl c2142tr
noncomputable def c2142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2142t⟩
theorem c2142tll_closed : every (GhostNGram.checkLocal c2142M c2142S 2) c2142tll.values = true := by
  decide +kernel
theorem c2142tlr_closed : every (GhostNGram.checkLocal c2142M c2142S 2) c2142tlr.values = true := by
  decide +kernel
theorem c2142tl_closed : every (GhostNGram.checkLocal c2142M c2142S 2) c2142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c2142tll c2142tlr (by decide +kernel) c2142tll_closed c2142tlr_closed
theorem c2142trl_closed : every (GhostNGram.checkLocal c2142M c2142S 2) c2142trl.values = true := by
  decide +kernel
theorem c2142trr_closed : every (GhostNGram.checkLocal c2142M c2142S 2) c2142trr.values = true := by
  decide +kernel
theorem c2142tr_closed : every (GhostNGram.checkLocal c2142M c2142S 2) c2142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c2142trl c2142trr (by decide +kernel) c2142trl_closed c2142trr_closed
theorem c2142t_closed : every (GhostNGram.checkLocal c2142M c2142S 2) c2142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c2142tl c2142tr (by decide +kernel) c2142tl_closed c2142tr_closed
noncomputable def c2142 : VerifiedNonhalting4 := ⟨c2142M,
  GhostNGram.check_neverHalts c2142M c2142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2142t_closed)⟩
noncomputable def c2143M : Machine 4 := unpackMachine4 777029597
noncomputable def c2143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcf30e303830e3c3bccdc3c4ccdc0c403003f30fc03c4c32
noncomputable def c2143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2143t⟩
theorem c2143t_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143t.values = true := by
  decide +kernel
noncomputable def c2143 : VerifiedNonhalting4 := ⟨c2143M,
  GhostNGram.check_neverHalts c2143M c2143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2143t_closed)⟩
noncomputable def c2144M : Machine 4 := unpackMachine4 777069597
noncomputable def c2144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f038c3230383f333f40f1c3c70fc00c00fcc0c7cfd
noncomputable def c2144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2144t⟩
theorem c2144t_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144t.values = true := by
  decide +kernel
noncomputable def c2144 : VerifiedNonhalting4 := ⟨c2144M,
  GhostNGram.check_neverHalts c2144M c2144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2144t_closed)⟩
noncomputable def c2145M : Machine 4 := unpackMachine4 777101597
noncomputable def c2145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdc0f70fd3fc43f1cfc7ff133c40f1c3c70fc00c00fcc0c7cf1
noncomputable def c2145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3ff3bcce3f383f3f038c323038ffd0ff73fdfff4cce
noncomputable def c2145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2145tl c2145tr
noncomputable def c2145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2145t⟩
theorem c2145tl_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tl.values = true := by
  decide +kernel
theorem c2145tr_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tr.values = true := by
  decide +kernel
theorem c2145t_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2145tl c2145tr (by decide +kernel) c2145tl_closed c2145tr_closed
noncomputable def c2145 : VerifiedNonhalting4 := ⟨c2145M,
  GhostNGram.check_neverHalts c2145M c2145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2145t_closed)⟩
noncomputable def c2146M : Machine 4 := unpackMachine4 777109597
noncomputable def c2146tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff433fd303f4f0fd00ff4c031003c4c0fc000c00ff003ff00ff1
noncomputable def c2146tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc0ff30cf380fce0ff380ff20ffcb303233ff43ffd0cfc8300e
noncomputable def c2146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2146tl c2146tr
noncomputable def c2146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2146t⟩
theorem c2146tl_closed : every (GhostNGram.checkLocal c2146M c2146S 2) c2146tl.values = true := by
  decide +kernel
theorem c2146tr_closed : every (GhostNGram.checkLocal c2146M c2146S 2) c2146tr.values = true := by
  decide +kernel
theorem c2146t_closed : every (GhostNGram.checkLocal c2146M c2146S 2) c2146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2146tl c2146tr (by decide +kernel) c2146tl_closed c2146tr_closed
noncomputable def c2146 : VerifiedNonhalting4 := ⟨c2146M,
  GhostNGram.check_neverHalts c2146M c2146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2146t_closed)⟩
noncomputable def c2147M : Machine 4 := unpackMachine4 840973597
noncomputable def c2147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f338c0e33383f3c0340f1c3c70fc00c00fcc0c4c32
noncomputable def c2147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2147t⟩
theorem c2147t_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147t.values = true := by
  decide +kernel
noncomputable def c2147 : VerifiedNonhalting4 := ⟨c2147M,
  GhostNGram.check_neverHalts c2147M c2147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2147t_closed)⟩
noncomputable def c2148M : Machine 4 := unpackMachine4 840981597
noncomputable def c2148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcce3038cce0fcf00d03c70f100c403003f30fcc0c4c32
noncomputable def c2148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2148t⟩
theorem c2148t_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148t.values = true := by
  decide +kernel
noncomputable def c2148 : VerifiedNonhalting4 := ⟨c2148M,
  GhostNGram.check_neverHalts c2148M c2148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2148t_closed)⟩
noncomputable def c2149M : Machine 4 := unpackMachine4 840989597
noncomputable def c2149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc40f1c3c43f103f30fc00c00f0c3c3031
noncomputable def c2149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff33038ccec03403230cbcce
noncomputable def c2149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2149tl c2149tr
noncomputable def c2149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2149t⟩
theorem c2149tl_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149tl.values = true := by
  decide +kernel
theorem c2149tr_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149tr.values = true := by
  decide +kernel
theorem c2149t_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2149tl c2149tr (by decide +kernel) c2149tl_closed c2149tr_closed
noncomputable def c2149 : VerifiedNonhalting4 := ⟨c2149M,
  GhostNGram.check_neverHalts c2149M c2149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2149t_closed)⟩
noncomputable def c2150M : Machine 4 := unpackMachine4 840997597
noncomputable def c2150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcc033333bcce0fccc32c3c700dc0c403003f30fc03c4c0e
noncomputable def c2150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2150t⟩
theorem c2150t_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150t.values = true := by
  decide +kernel
noncomputable def c2150 : VerifiedNonhalting4 := ⟨c2150M,
  GhostNGram.check_neverHalts c2150M c2150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2150t_closed)⟩
noncomputable def c2151M : Machine 4 := unpackMachine4 841013597
noncomputable def c2151tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f764ab87c46454001df100964ab87c44dd92ae1f1005b8012ab000000000600055000779400012ae1e5191b8012ab0
noncomputable def c2151tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x137602558e14b220957176ec88255c5d0258095638591500008c90000000ca04b76000091d8dd800024740028255c5d
noncomputable def c2151tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014401) c2151tll c2151tlr
noncomputable def c2151trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f7bcab863e00132ae18f809bcab863e4def2ae18f805b800763e2a8a0000e0a2a88000382000a000143991b800763e
noncomputable def c2151trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f7bd70fbb300135c3eecc09bd70fbb34def5c3eecd2c880efbabbb220049558000570f483000a03beeaeec880efbab
noncomputable def c2151tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1290771965270) c2151trl c2151trr
noncomputable def c2151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3261493237985) c2151tl c2151tr
noncomputable def c2151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x4ab804aa00480038000), (unpackWindows 15 3 5 0x17bdd37bb237026e02deec8a591bdd89bb0096322a015400240028000), c2151t⟩
theorem c2151tll_closed : every (GhostNGram.checkLocal c2151M c2151S 2) c2151tll.values = true := by
  decide +kernel
theorem c2151tlr_closed : every (GhostNGram.checkLocal c2151M c2151S 2) c2151tlr.values = true := by
  decide +kernel
theorem c2151tl_closed : every (GhostNGram.checkLocal c2151M c2151S 2) c2151tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014401) c2151tll c2151tlr (by decide +kernel) c2151tll_closed c2151tlr_closed
theorem c2151trl_closed : every (GhostNGram.checkLocal c2151M c2151S 2) c2151trl.values = true := by
  decide +kernel
theorem c2151trr_closed : every (GhostNGram.checkLocal c2151M c2151S 2) c2151trr.values = true := by
  decide +kernel
theorem c2151tr_closed : every (GhostNGram.checkLocal c2151M c2151S 2) c2151tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1290771965270) c2151trl c2151trr (by decide +kernel) c2151trl_closed c2151trr_closed
theorem c2151t_closed : every (GhostNGram.checkLocal c2151M c2151S 2) c2151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3261493237985) c2151tl c2151tr (by decide +kernel) c2151tl_closed c2151tr_closed
noncomputable def c2151 : VerifiedNonhalting4 := ⟨c2151M,
  GhostNGram.check_neverHalts c2151M c2151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2151t_closed)⟩
noncomputable def c2152M : Machine 4 := unpackMachine4 841069597
noncomputable def c2152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f338c0e33383f3c0f40f1c3c70fc00c00fcc0c4c32
noncomputable def c2152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2152t⟩
theorem c2152t_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152t.values = true := by
  decide +kernel
noncomputable def c2152 : VerifiedNonhalting4 := ⟨c2152M,
  GhostNGram.check_neverHalts c2152M c2152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2152t_closed)⟩
noncomputable def c2153M : Machine 4 := unpackMachine4 841093597
noncomputable def c2153tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff1f00f40ffc300c400f103fc03ff0000c0f0f00cfc0c0fc
noncomputable def c2153tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f303fccf0ce0cf383fce33ff7303230ff433fd03ff4300e
noncomputable def c2153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2153tl c2153tr
noncomputable def c2153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2153t⟩
theorem c2153tl_closed : every (GhostNGram.checkLocal c2153M c2153S 2) c2153tl.values = true := by
  decide +kernel
theorem c2153tr_closed : every (GhostNGram.checkLocal c2153M c2153S 2) c2153tr.values = true := by
  decide +kernel
theorem c2153t_closed : every (GhostNGram.checkLocal c2153M c2153S 2) c2153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2153tl c2153tr (by decide +kernel) c2153tl_closed c2153tr_closed
noncomputable def c2153 : VerifiedNonhalting4 := ⟨c2153M,
  GhostNGram.check_neverHalts c2153M c2153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2153t_closed)⟩
noncomputable def c2154M : Machine 4 := unpackMachine4 841101597
noncomputable def c2154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc3c4cf1f3c703100c00fcc3f00f1
noncomputable def c2154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcce303bc0e33383f3
noncomputable def c2154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2154tl c2154tr
noncomputable def c2154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2154t⟩
theorem c2154tl_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tl.values = true := by
  decide +kernel
theorem c2154tr_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tr.values = true := by
  decide +kernel
theorem c2154t_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2154tl c2154tr (by decide +kernel) c2154tl_closed c2154tr_closed
noncomputable def c2154 : VerifiedNonhalting4 := ⟨c2154M,
  GhostNGram.check_neverHalts c2154M c2154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2154t_closed)⟩
noncomputable def c2155M : Machine 4 := unpackMachine4 841117597
noncomputable def c2155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ec3c703d30cb03100c00fcc3f00f1
noncomputable def c2155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcf3333bcce33cc3f3
noncomputable def c2155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2155tl c2155tr
noncomputable def c2155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2155t⟩
theorem c2155tl_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tl.values = true := by
  decide +kernel
theorem c2155tr_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tr.values = true := by
  decide +kernel
theorem c2155t_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2155tl c2155tr (by decide +kernel) c2155tl_closed c2155tr_closed
noncomputable def c2155 : VerifiedNonhalting4 := ⟨c2155M,
  GhostNGram.check_neverHalts c2155M c2155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2155t_closed)⟩
noncomputable def c2156M : Machine 4 := unpackMachine4 2184965597
noncomputable def c2156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf130c80f1c3c4cf103f30fc00c3030c0f3031
noncomputable def c2156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fff3f03cccf0fcf3f3f038cf3f3ccff3
noncomputable def c2156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2156tl c2156tr
noncomputable def c2156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2156t⟩
theorem c2156tl_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tl.values = true := by
  decide +kernel
theorem c2156tr_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tr.values = true := by
  decide +kernel
theorem c2156t_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2156tl c2156tr (by decide +kernel) c2156tl_closed c2156tr_closed
noncomputable def c2156 : VerifiedNonhalting4 := ⟨c2156M,
  GhostNGram.check_neverHalts c2156M c2156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2156t_closed)⟩
noncomputable def c2157M : Machine 4 := unpackMachine4 4744965597
noncomputable def c2157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fff3333f3f330383f33fccc3203c70f100c403003f30fcc0c700e
noncomputable def c2157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2157t⟩
theorem c2157t_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157t.values = true := by
  decide +kernel
noncomputable def c2157 : VerifiedNonhalting4 := ⟨c2157M,
  GhostNGram.check_neverHalts c2157M c2157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2157t_closed)⟩
noncomputable def c2158M : Machine 4 := unpackMachine4 11144965597
noncomputable def c2158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cff3333c3f3cc38f0ecfccc0ec3c4c32c0c403003f30fc03c430e
noncomputable def c2158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2158t⟩
theorem c2158t_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158t.values = true := by
  decide +kernel
noncomputable def c2158 : VerifiedNonhalting4 := ⟨c2158M,
  GhostNGram.check_neverHalts c2158M c2158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2158t_closed)⟩
noncomputable def c2159M : Machine 4 := unpackMachine4 14984965597
noncomputable def c2159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffffcccffcfccc0e0fccff3c3c703103c40fc00c3c3cc3f0c32
noncomputable def c2159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2159t⟩
theorem c2159t_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159t.values = true := by
  decide +kernel
noncomputable def c2159 : VerifiedNonhalting4 := ⟨c2159M,
  GhostNGram.check_neverHalts c2159M c2159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2159t_closed)⟩
noncomputable def c2160M : Machine 4 := unpackMachine4 17544965597
noncomputable def c2160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffffcccffcfcfc0e0fccff330c80f1c3c70fc00c00fcc0c4c0e
noncomputable def c2160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2160t⟩
theorem c2160t_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160t.values = true := by
  decide +kernel
noncomputable def c2160 : VerifiedNonhalting4 := ⟨c2160M,
  GhostNGram.check_neverHalts c2160M c2160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2160t_closed)⟩
noncomputable def c2161M : Machine 4 := unpackMachine4 1032973597
noncomputable def c2161tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031003c40ffc00ff303fcc3ff3003cc03f00ff0000c033f00ffc0c0fc
noncomputable def c2161tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff333fccc3f30ff38c0f30cfcf30320c0380fcd30334c3cd33f3433ce
noncomputable def c2161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2161tl c2161tr
noncomputable def c2161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2161t⟩
theorem c2161tl_closed : every (GhostNGram.checkLocal c2161M c2161S 2) c2161tl.values = true := by
  decide +kernel
theorem c2161tr_closed : every (GhostNGram.checkLocal c2161M c2161S 2) c2161tr.values = true := by
  decide +kernel
theorem c2161t_closed : every (GhostNGram.checkLocal c2161M c2161S 2) c2161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2161tl c2161tr (by decide +kernel) c2161tl_closed c2161tr_closed
noncomputable def c2161 : VerifiedNonhalting4 := ⟨c2161M,
  GhostNGram.check_neverHalts c2161M c2161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2161t_closed)⟩
noncomputable def c2162M : Machine 4 := unpackMachine4 1032981597
noncomputable def c2162tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5500002812ab477d62c26ad1df58b0d33477d62c34cb00077940000000060000065e91800154001de500001df9794
noncomputable def c2162tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ab477e58f66ad000763dd334001d8f59a60000b1d0000000ca040003d2328156980002c740553f2fd25
noncomputable def c2162tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3627905188481) c2162tll c2162tlr
noncomputable def c2162trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x196280003825698fac67a59a63eb19e92a8a0000e095353eb19e964d403bf5555a600efd650154fac67a59353eb19e9
noncomputable def c2162trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x669803beb6c00280efcab569803beb6f4c99df5546000b97a5438aa99df55469aa677d55180003f2f483
noncomputable def c2162tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c2162trl c2162trr
noncomputable def c2162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457337072981) c2162tl c2162tr
noncomputable def c2162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x77e4efabf2f01df97a40038000), (unpackWindows 14 3 5 0x34cd4d5a2ab5a65b4c9cd532aa6cd315a6326a54d402a80028000), c2162t⟩
theorem c2162tll_closed : every (GhostNGram.checkLocal c2162M c2162S 2) c2162tll.values = true := by
  decide +kernel
theorem c2162tlr_closed : every (GhostNGram.checkLocal c2162M c2162S 2) c2162tlr.values = true := by
  decide +kernel
theorem c2162tl_closed : every (GhostNGram.checkLocal c2162M c2162S 2) c2162tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3627905188481) c2162tll c2162tlr (by decide +kernel) c2162tll_closed c2162tlr_closed
theorem c2162trl_closed : every (GhostNGram.checkLocal c2162M c2162S 2) c2162trl.values = true := by
  decide +kernel
theorem c2162trr_closed : every (GhostNGram.checkLocal c2162M c2162S 2) c2162trr.values = true := by
  decide +kernel
theorem c2162tr_closed : every (GhostNGram.checkLocal c2162M c2162S 2) c2162tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c2162trl c2162trr (by decide +kernel) c2162trl_closed c2162trr_closed
theorem c2162t_closed : every (GhostNGram.checkLocal c2162M c2162S 2) c2162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457337072981) c2162tl c2162tr (by decide +kernel) c2162tl_closed c2162tr_closed
noncomputable def c2162 : VerifiedNonhalting4 := ⟨c2162M,
  GhostNGram.check_neverHalts c2162M c2162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2162t_closed)⟩
noncomputable def c2163M : Machine 4 := unpackMachine4 1032989597
noncomputable def c2163tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6618001e32315500078c85618001e3200001df7794000000006000005de91800154001de52b5500078c8
noncomputable def c2163tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc56a03c6aa40553eefc25ad6a03c6aa7155000091d0000000ca040003d23281ad540002475986000091d
noncomputable def c2163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014401) c2163tll c2163tlr
noncomputable def c2163trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000143aaa90000382c3240000e0958600efc5d662a03c6aa4aac00f1ab1c33003c6ac4aa28000382
noncomputable def c2163trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa03beead98a80075460000fbbd20f15a8007546c330001d8f8aac1df763ead6a001d51958a8007546
noncomputable def c2163tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 769561870) c2163trl c2163trr
noncomputable def c2163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1480288311977) c2163tl c2163tr
noncomputable def c2163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xefbbeef01df77a40038000), (unpackWindows 13 3 5 0x61982ab0cc5558ae2b5ad6acc3158662aaad5402a80028000), c2163t⟩
theorem c2163tll_closed : every (GhostNGram.checkLocal c2163M c2163S 2) c2163tll.values = true := by
  decide +kernel
theorem c2163tlr_closed : every (GhostNGram.checkLocal c2163M c2163S 2) c2163tlr.values = true := by
  decide +kernel
theorem c2163tl_closed : every (GhostNGram.checkLocal c2163M c2163S 2) c2163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014401) c2163tll c2163tlr (by decide +kernel) c2163tll_closed c2163tlr_closed
theorem c2163trl_closed : every (GhostNGram.checkLocal c2163M c2163S 2) c2163trl.values = true := by
  decide +kernel
theorem c2163trr_closed : every (GhostNGram.checkLocal c2163M c2163S 2) c2163trr.values = true := by
  decide +kernel
theorem c2163tr_closed : every (GhostNGram.checkLocal c2163M c2163S 2) c2163tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 769561870) c2163trl c2163trr (by decide +kernel) c2163trl_closed c2163trr_closed
theorem c2163t_closed : every (GhostNGram.checkLocal c2163M c2163S 2) c2163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1480288311977) c2163tl c2163tr (by decide +kernel) c2163tl_closed c2163tr_closed
noncomputable def c2163 : VerifiedNonhalting4 := ⟨c2163M,
  GhostNGram.check_neverHalts c2163M c2163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2163t_closed)⟩
noncomputable def c2164M : Machine 4 := unpackMachine4 1033013597
noncomputable def c2164tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ff0c3fc03ff0c0fccfcc00ff0333f3333000cc033300f0c000300c0c33030cf0c03f30
noncomputable def c2164tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcd30c34cf0d300340ff133fc4cc0d333c4c0f1033c4cf31330c4c331003c4c3f1
noncomputable def c2164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c2164tll c2164tlr
noncomputable def c2164trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0e0c03b300eccfcb30f2cf3cb3ff2ccccb3032cf0c8c3cd03334cccd33f373f32
noncomputable def c2164trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff303fcc3ff30cfcc3fcecff3b33f30cf3b30cecf3383f0e0cc3b330ecfc3b33ce
noncomputable def c2164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211982) c2164trl c2164trr
noncomputable def c2164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2164tl c2164tr
noncomputable def c2164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2164t⟩
theorem c2164tll_closed : every (GhostNGram.checkLocal c2164M c2164S 2) c2164tll.values = true := by
  decide +kernel
theorem c2164tlr_closed : every (GhostNGram.checkLocal c2164M c2164S 2) c2164tlr.values = true := by
  decide +kernel
theorem c2164tl_closed : every (GhostNGram.checkLocal c2164M c2164S 2) c2164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c2164tll c2164tlr (by decide +kernel) c2164tll_closed c2164tlr_closed
theorem c2164trl_closed : every (GhostNGram.checkLocal c2164M c2164S 2) c2164trl.values = true := by
  decide +kernel
theorem c2164trr_closed : every (GhostNGram.checkLocal c2164M c2164S 2) c2164trr.values = true := by
  decide +kernel
theorem c2164tr_closed : every (GhostNGram.checkLocal c2164M c2164S 2) c2164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211982) c2164trl c2164trr (by decide +kernel) c2164trl_closed c2164trr_closed
theorem c2164t_closed : every (GhostNGram.checkLocal c2164M c2164S 2) c2164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2164tl c2164tr (by decide +kernel) c2164tl_closed c2164tr_closed
noncomputable def c2164 : VerifiedNonhalting4 := ⟨c2164M,
  GhostNGram.check_neverHalts c2164M c2164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2164t_closed)⟩
noncomputable def c2165M : Machine 4 := unpackMachine4 1033029597
noncomputable def c2165tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333400f103fc4c0cd033f00ffc000c00ff0303f0c031
noncomputable def c2165tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc3fce00fcc33f30fcc8300e33f3730320ccc833ce
noncomputable def c2165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c2165tl c2165tr
noncomputable def c2165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2165t⟩
theorem c2165tl_closed : every (GhostNGram.checkLocal c2165M c2165S 2) c2165tl.values = true := by
  decide +kernel
theorem c2165tr_closed : every (GhostNGram.checkLocal c2165M c2165S 2) c2165tr.values = true := by
  decide +kernel
theorem c2165t_closed : every (GhostNGram.checkLocal c2165M c2165S 2) c2165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c2165tl c2165tr (by decide +kernel) c2165tl_closed c2165tr_closed
noncomputable def c2165 : VerifiedNonhalting4 := ⟨c2165M,
  GhostNGram.check_neverHalts c2165M c2165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2165t_closed)⟩
noncomputable def c2166M : Machine 4 := unpackMachine4 1033037597
noncomputable def c2166tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333400f103fc4c0cd033f00ffc000c00ff0303f0c031
noncomputable def c2166tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc3f3300fcc33f30cf383fce33f3730320c0383333
noncomputable def c2166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c2166tl c2166tr
noncomputable def c2166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2166t⟩
theorem c2166tl_closed : every (GhostNGram.checkLocal c2166M c2166S 2) c2166tl.values = true := by
  decide +kernel
theorem c2166tr_closed : every (GhostNGram.checkLocal c2166M c2166S 2) c2166tr.values = true := by
  decide +kernel
theorem c2166t_closed : every (GhostNGram.checkLocal c2166M c2166S 2) c2166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c2166tl c2166tr (by decide +kernel) c2166tl_closed c2166tr_closed
noncomputable def c2166 : VerifiedNonhalting4 := ⟨c2166M,
  GhostNGram.check_neverHalts c2166M c2166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2166t_closed)⟩
noncomputable def c2167M : Machine 4 := unpackMachine4 1033069597
noncomputable def c2167tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff4cffd03fc4c03d303f4cffc300c4c0fc000c00ff003ff000f1
noncomputable def c2167tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcf3ff30cfcf33f303fcf33ce0ff3b30ce0c03b300e0cf3b3fce
noncomputable def c2167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2167tl c2167tr
noncomputable def c2167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2167t⟩
theorem c2167tl_closed : every (GhostNGram.checkLocal c2167M c2167S 2) c2167tl.values = true := by
  decide +kernel
theorem c2167tr_closed : every (GhostNGram.checkLocal c2167M c2167S 2) c2167tr.values = true := by
  decide +kernel
theorem c2167t_closed : every (GhostNGram.checkLocal c2167M c2167S 2) c2167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2167tl c2167tr (by decide +kernel) c2167tl_closed c2167tr_closed
noncomputable def c2167 : VerifiedNonhalting4 := ⟨c2167M,
  GhostNGram.check_neverHalts c2167M c2167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2167t_closed)⟩
noncomputable def c2168M : Machine 4 := unpackMachine4 1033093597
noncomputable def c2168tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff103ff0c031003c43ff0000c033f003fc0c0fc
noncomputable def c2168tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff30cf383fce0cfcf303230ff40ffd33ff4300e
noncomputable def c2168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2168tl c2168tr
noncomputable def c2168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2168t⟩
theorem c2168tl_closed : every (GhostNGram.checkLocal c2168M c2168S 2) c2168tl.values = true := by
  decide +kernel
theorem c2168tr_closed : every (GhostNGram.checkLocal c2168M c2168S 2) c2168tr.values = true := by
  decide +kernel
theorem c2168t_closed : every (GhostNGram.checkLocal c2168M c2168S 2) c2168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2168tl c2168tr (by decide +kernel) c2168tl_closed c2168tr_closed
noncomputable def c2168 : VerifiedNonhalting4 := ⟨c2168M,
  GhostNGram.check_neverHalts c2168M c2168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2168t_closed)⟩
noncomputable def c2169M : Machine 4 := unpackMachine4 1033109597
noncomputable def c2169tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fd003c40ff1303f40ffc000c00ff0303f0c031
noncomputable def c2169tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc3fce0cfcc300ecc0c833f20ffc833ce
noncomputable def c2169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2169tl c2169tr
noncomputable def c2169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2169t⟩
theorem c2169tl_closed : every (GhostNGram.checkLocal c2169M c2169S 2) c2169tl.values = true := by
  decide +kernel
theorem c2169tr_closed : every (GhostNGram.checkLocal c2169M c2169S 2) c2169tr.values = true := by
  decide +kernel
theorem c2169t_closed : every (GhostNGram.checkLocal c2169M c2169S 2) c2169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2169tl c2169tr (by decide +kernel) c2169tl_closed c2169tr_closed
noncomputable def c2169 : VerifiedNonhalting4 := ⟨c2169M,
  GhostNGram.check_neverHalts c2169M c2169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2169t_closed)⟩
noncomputable def c2170M : Machine 4 := unpackMachine4 1033117597
noncomputable def c2170tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f400f103fc40ffc000c00ff0303f0c031
noncomputable def c2170tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc33f303fcc33ce33ff730320c0383fce
noncomputable def c2170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2170tl c2170tr
noncomputable def c2170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2170t⟩
theorem c2170tl_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170tl.values = true := by
  decide +kernel
theorem c2170tr_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170tr.values = true := by
  decide +kernel
theorem c2170t_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2170tl c2170tr (by decide +kernel) c2170tl_closed c2170tr_closed
noncomputable def c2170 : VerifiedNonhalting4 := ⟨c2170M,
  GhostNGram.check_neverHalts c2170M c2170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2170t_closed)⟩
noncomputable def c2171M : Machine 4 := unpackMachine4 1096973597
noncomputable def c2171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cdffc700dcfc70f10fc4ff1c0c43fccff00fc00c003cc3f00f1
noncomputable def c2171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3c3cffce03cc3f3f338c0e333bfcdcf34fcd30c8fce
noncomputable def c2171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2171tl c2171tr
noncomputable def c2171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2171t⟩
theorem c2171tl_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171tl.values = true := by
  decide +kernel
theorem c2171tr_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171tr.values = true := by
  decide +kernel
theorem c2171t_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2171tl c2171tr (by decide +kernel) c2171tl_closed c2171tr_closed
noncomputable def c2171 : VerifiedNonhalting4 := ⟨c2171M,
  GhostNGram.check_neverHalts c2171M c2171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2171t_closed)⟩
noncomputable def c2172M : Machine 4 := unpackMachine4 1096981597
noncomputable def c2172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0340cdffc73f13fc400dc3c703103c70fc00c00fc00c43f1
noncomputable def c2172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fccfceff3b3f33338c323038fcd0f373cdff37cce
noncomputable def c2172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2172tl c2172tr
noncomputable def c2172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2172t⟩
theorem c2172tl_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172tl.values = true := by
  decide +kernel
theorem c2172tr_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172tr.values = true := by
  decide +kernel
theorem c2172t_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2172tl c2172tr (by decide +kernel) c2172tl_closed c2172tr_closed
noncomputable def c2172 : VerifiedNonhalting4 := ⟨c2172M,
  GhostNGram.check_neverHalts c2172M c2172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2172t_closed)⟩
noncomputable def c2173M : Machine 4 := unpackMachine4 1096989597
noncomputable def c2173tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c40fc00c00f0c3c30fc
noncomputable def c2173tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf340cdc33400dcfc4ff1ffc700d
noncomputable def c2173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2173tll c2173tlr
noncomputable def c2173trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce30380cec338c323f37fcd00c800e
noncomputable def c2173trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcffce0f3b3ce3f383f3
noncomputable def c2173tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2173trl c2173trr
noncomputable def c2173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2173tl c2173tr
noncomputable def c2173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2173t⟩
theorem c2173tll_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tll.values = true := by
  decide +kernel
theorem c2173tlr_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tlr.values = true := by
  decide +kernel
theorem c2173tl_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2173tll c2173tlr (by decide +kernel) c2173tll_closed c2173tlr_closed
theorem c2173trl_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173trl.values = true := by
  decide +kernel
theorem c2173trr_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173trr.values = true := by
  decide +kernel
theorem c2173tr_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2173trl c2173trr (by decide +kernel) c2173trl_closed c2173trr_closed
theorem c2173t_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2173tl c2173tr (by decide +kernel) c2173tl_closed c2173tr_closed
noncomputable def c2173 : VerifiedNonhalting4 := ⟨c2173M,
  GhostNGram.check_neverHalts c2173M c2173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2173t_closed)⟩
noncomputable def c2174M : Machine 4 := unpackMachine4 1097013597
noncomputable def c2174tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcffc333f0c3fccfcc00f300fcc0c0fc0ccc33c3000cc33030000c030300f0c33330
noncomputable def c2174tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c3400cd33034cff130034c30d333c4c0f1033c4cf31330c4c331003c4c3f1
noncomputable def c2174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c2174tll c2174tlr
noncomputable def c2174trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc8300ecf3cb3f32cc3cb33f2cf0c8cfcdcc0c8c3cd03334cccd03f373332
noncomputable def c2174trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcf3ff30cfcf33cecff3b33f3cc3383f0ecfc38330e0f03b3c0eccc3b3cce
noncomputable def c2174tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c2174trl c2174trr
noncomputable def c2174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2174tl c2174tr
noncomputable def c2174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2174t⟩
theorem c2174tll_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174tll.values = true := by
  decide +kernel
theorem c2174tlr_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174tlr.values = true := by
  decide +kernel
theorem c2174tl_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c2174tll c2174tlr (by decide +kernel) c2174tll_closed c2174tlr_closed
theorem c2174trl_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174trl.values = true := by
  decide +kernel
theorem c2174trr_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174trr.values = true := by
  decide +kernel
theorem c2174tr_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c2174trl c2174trr (by decide +kernel) c2174trl_closed c2174trr_closed
theorem c2174t_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2174tl c2174tr (by decide +kernel) c2174tl_closed c2174tr_closed
noncomputable def c2174 : VerifiedNonhalting4 := ⟨c2174M,
  GhostNGram.check_neverHalts c2174M c2174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2174t_closed)⟩
noncomputable def c2175M : Machine 4 := unpackMachine4 1097029597
noncomputable def c2175tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3130cc4c3fc33ff0c031303f00cfc000c00cf0003f0ccfc
noncomputable def c2175tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cd03f34cf0d30334cccd30034cc0d003c403f103fc4c30d
noncomputable def c2175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c2175tll c2175tlr
noncomputable def c2175trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f2cf3c80f320fccb3f32cf0c833320c0cb30320f0cb3332
noncomputable def c2175trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc3fce00fcc33f30c3383ccecffc8300e0f03833ce
noncomputable def c2175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c2175trl c2175trr
noncomputable def c2175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2175tl c2175tr
noncomputable def c2175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2175t⟩
theorem c2175tll_closed : every (GhostNGram.checkLocal c2175M c2175S 2) c2175tll.values = true := by
  decide +kernel
theorem c2175tlr_closed : every (GhostNGram.checkLocal c2175M c2175S 2) c2175tlr.values = true := by
  decide +kernel
theorem c2175tl_closed : every (GhostNGram.checkLocal c2175M c2175S 2) c2175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c2175tll c2175tlr (by decide +kernel) c2175tll_closed c2175tlr_closed
theorem c2175trl_closed : every (GhostNGram.checkLocal c2175M c2175S 2) c2175trl.values = true := by
  decide +kernel
theorem c2175trr_closed : every (GhostNGram.checkLocal c2175M c2175S 2) c2175trr.values = true := by
  decide +kernel
theorem c2175tr_closed : every (GhostNGram.checkLocal c2175M c2175S 2) c2175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c2175trl c2175trr (by decide +kernel) c2175trl_closed c2175trr_closed
theorem c2175t_closed : every (GhostNGram.checkLocal c2175M c2175S 2) c2175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2175tl c2175tr (by decide +kernel) c2175tl_closed c2175tr_closed
noncomputable def c2175 : VerifiedNonhalting4 := ⟨c2175M,
  GhostNGram.check_neverHalts c2175M c2175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2175t_closed)⟩
noncomputable def c2176M : Machine 4 := unpackMachine4 1097037597
noncomputable def c2176tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff1333c4c3f1303c4cf31003c40cf1330c4cffc300c4ccfc000c0c0fc30ff0c331
noncomputable def c2176tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccccb3f32cc0c80fcd33f373c3233334c0cd03334cf0d33034c30d00334c3cd
noncomputable def c2176tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c2176tll c2176tlr
noncomputable def c2176trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf33b33cecfc3b330e0fc3b30cecf03b300e0f03b3ff2cf3cb33f20c038330e
noncomputable def c2176trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcf3ff30cfcc3f33cfccf33f3ccccc03330cccc3c330c0cf3033cf0cc0f33
noncomputable def c2176tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c2176trl c2176trr
noncomputable def c2176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2176tl c2176tr
noncomputable def c2176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2176t⟩
theorem c2176tll_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176tll.values = true := by
  decide +kernel
theorem c2176tlr_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176tlr.values = true := by
  decide +kernel
theorem c2176tl_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c2176tll c2176tlr (by decide +kernel) c2176tll_closed c2176tlr_closed
theorem c2176trl_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176trl.values = true := by
  decide +kernel
theorem c2176trr_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176trr.values = true := by
  decide +kernel
theorem c2176tr_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c2176trl c2176trr (by decide +kernel) c2176trl_closed c2176trr_closed
theorem c2176t_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2176tl c2176tr (by decide +kernel) c2176tl_closed c2176tr_closed
noncomputable def c2176 : VerifiedNonhalting4 := ⟨c2176M,
  GhostNGram.check_neverHalts c2176M c2176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2176t_closed)⟩
noncomputable def c2177M : Machine 4 := unpackMachine4 1097069597
noncomputable def c2177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd0ff7ff1cfc4ff1c0f40f1c3c70fc00c00fcc0c43f1
noncomputable def c2177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3ff383f3cfccccef338c323ff7ffd3038fce
noncomputable def c2177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2177tl c2177tr
noncomputable def c2177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2177t⟩
theorem c2177tl_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tl.values = true := by
  decide +kernel
theorem c2177tr_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tr.values = true := by
  decide +kernel
theorem c2177t_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2177tl c2177tr (by decide +kernel) c2177tl_closed c2177tr_closed
noncomputable def c2177 : VerifiedNonhalting4 := ⟨c2177M,
  GhostNGram.check_neverHalts c2177M c2177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2177t_closed)⟩
noncomputable def c2178M : Machine 4 := unpackMachine4 1097093597
noncomputable def c2178tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc4c031003c43ff0000c033f003fc0c0fc
noncomputable def c2178tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcc33ce0ff3b303230ff40ffd33ff4300e
noncomputable def c2178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2178tl c2178tr
noncomputable def c2178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2178t⟩
theorem c2178tl_closed : every (GhostNGram.checkLocal c2178M c2178S 2) c2178tl.values = true := by
  decide +kernel
theorem c2178tr_closed : every (GhostNGram.checkLocal c2178M c2178S 2) c2178tr.values = true := by
  decide +kernel
theorem c2178t_closed : every (GhostNGram.checkLocal c2178M c2178S 2) c2178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2178tl c2178tr (by decide +kernel) c2178tl_closed c2178tr_closed
noncomputable def c2178 : VerifiedNonhalting4 := ⟨c2178M,
  GhostNGram.check_neverHalts c2178M c2178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2178t_closed)⟩
noncomputable def c2179M : Machine 4 := unpackMachine4 1097101597
noncomputable def c2179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f70fd3fc43f1cfc7ff133c40f1c3c70fc00c00fcc0c7cf1
noncomputable def c2179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fccfceff3b3f33338c0ef03bffdcff4ffd30cbcce
noncomputable def c2179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2179tl c2179tr
noncomputable def c2179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2179t⟩
theorem c2179tl_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tl.values = true := by
  decide +kernel
theorem c2179tr_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tr.values = true := by
  decide +kernel
theorem c2179t_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2179tl c2179tr (by decide +kernel) c2179tl_closed c2179tr_closed
noncomputable def c2179 : VerifiedNonhalting4 := ⟨c2179M,
  GhostNGram.check_neverHalts c2179M c2179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2179t_closed)⟩
noncomputable def c2180M : Machine 4 := unpackMachine4 1097109597
noncomputable def c2180tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff40ff1303f4c3fd03ff0c031000c00ff0303f000f1
noncomputable def c2180tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff30cf383fce0cfcc3ff2cc0c833f203fc8300e
noncomputable def c2180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2180tl c2180tr
noncomputable def c2180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2180t⟩
theorem c2180tl_closed : every (GhostNGram.checkLocal c2180M c2180S 2) c2180tl.values = true := by
  decide +kernel
theorem c2180tr_closed : every (GhostNGram.checkLocal c2180M c2180S 2) c2180tr.values = true := by
  decide +kernel
theorem c2180t_closed : every (GhostNGram.checkLocal c2180M c2180S 2) c2180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2180tl c2180tr (by decide +kernel) c2180tl_closed c2180tr_closed
noncomputable def c2180 : VerifiedNonhalting4 := ⟨c2180M,
  GhostNGram.check_neverHalts c2180M c2180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2180t_closed)⟩
noncomputable def c2181M : Machine 4 := unpackMachine4 1097117597
noncomputable def c2181t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcc33f303fcc33cecc0c8300e0ff380ffd303f4c3fd003c40030303f0c03103fc4cffd
noncomputable def c2181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2181t⟩
theorem c2181t_closed : every (GhostNGram.checkLocal c2181M c2181S 2) c2181t.values = true := by
  decide +kernel
noncomputable def c2181 : VerifiedNonhalting4 := ⟨c2181M,
  GhostNGram.check_neverHalts c2181M c2181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2181t_closed)⟩
noncomputable def c2182M : Machine 4 := unpackMachine4 1160973597
noncomputable def c2182tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30f34c0cd00f3400f1c3ff0c03103fc703fc303f003fc003f0003003fc3003cc03f00ffc
noncomputable def c2182tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff30cfcc0ff300fcc3fce303ccc3f30cf383ff20c03833f233f37303203fc80fce
noncomputable def c2182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2182tl c2182tr
noncomputable def c2182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2182t⟩
theorem c2182tl_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182tl.values = true := by
  decide +kernel
theorem c2182tr_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182tr.values = true := by
  decide +kernel
theorem c2182t_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2182tl c2182tr (by decide +kernel) c2182tl_closed c2182tr_closed
noncomputable def c2182 : VerifiedNonhalting4 := ⟨c2182M,
  GhostNGram.check_neverHalts c2182M c2182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2182t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c2183M : Machine 4 := unpackMachine4 1160981597
noncomputable def c2183tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6d076df1540005eb1db944d076df1540ef0007535779400030771e50000c1d463c001d4d7cac0000281da30dbd63e00540000281001cdbd63e000000001800150001da53cac00076949a30dbd63e00000003281
noncomputable def c2183tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xc79403b6f8c00280edea3779403b6f8f689b6f5446463c76deaaa689b6f54460036dbd51180001dbd716560a0000e08002800040e001c03b7dd768c00edf5d44d17ac67841b45eb19e12a0a0000e080ef1db7aaa
noncomputable def c2183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2648922054493) c2183tl c2183tr
noncomputable def c2183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1db76dea03b40038000), (unpackWindows 16 3 5 0x463c077800df958da313463689cd13001d8f29de5036844d002a00028000), c2183t⟩
theorem c2183tl_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183tl.values = true := by
  decide +kernel
theorem c2183tr_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183tr.values = true := by
  decide +kernel
theorem c2183t_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2648922054493) c2183tl c2183tr (by decide +kernel) c2183tl_closed c2183tr_closed
noncomputable def c2183 : VerifiedNonhalting4 := ⟨c2183M,
  GhostNGram.check_neverHalts c2183M c2183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2183t_closed)⟩
noncomputable def c2184M : Machine 4 := unpackMachine4 1160989597
noncomputable def c2184tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f100fc7c0fc300c400f1303c3c0f0000c000f0c03c0c0fc
noncomputable def c2184tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cdc0f34000d30037c00dccfc4f3f130fc7c3f10cfc7f3f1
noncomputable def c2184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c2184tll c2184tlr
noncomputable def c2184trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cefc33b00ce0c33b30cecc0c8300ef0f340032c00c800ce
noncomputable def c2184trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcfffce0cfcf33f30ff3b3fcec3f38cfcef3f38ffce
noncomputable def c2184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c2184trl c2184trr
noncomputable def c2184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c2184tl c2184tr
noncomputable def c2184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2184t⟩
theorem c2184tll_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tll.values = true := by
  decide +kernel
theorem c2184tlr_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tlr.values = true := by
  decide +kernel
theorem c2184tl_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c2184tll c2184tlr (by decide +kernel) c2184tll_closed c2184tlr_closed
theorem c2184trl_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184trl.values = true := by
  decide +kernel
theorem c2184trr_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184trr.values = true := by
  decide +kernel
theorem c2184tr_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c2184trl c2184trr (by decide +kernel) c2184trl_closed c2184trr_closed
theorem c2184t_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c2184tl c2184tr (by decide +kernel) c2184tl_closed c2184tr_closed
noncomputable def c2184 : VerifiedNonhalting4 := ⟨c2184M,
  GhostNGram.check_neverHalts c2184M c2184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2184t_closed)⟩
noncomputable def c2185M : Machine 4 := unpackMachine4 1161013597
noncomputable def c2185tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x14fb65a888964010a6c00a227b2425cbaa00074a6cbb200074a6c000059c3238000109c323800000000600000168c06000a200071614449c0103e50
noncomputable def c2185tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x30a0100006030a012f192ba9b80af192ba9b800a200000a01af569b69f104eaa7b26b5c5f89acabef0a389acabef02f569b69f10836a7b26b5c
noncomputable def c2185tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 724151484128) c2185tlll c2185tllr
noncomputable def c2185tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xa899214e71001655f5e89003838b384d0039921384d0a8838b4e710a21b2d2e31baa000036410001b2d18154e50000201db2c0000201dbb200003641
noncomputable def c2185tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xc4f1935950d105dd4dab19ab103a5b2e98d803a574fd44e1935950daf1881fbad92f18853bad94ea9b4faec98369b4faec92f1881fbad9af18853bad9
noncomputable def c2185tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 723838266525) c2185tlrl c2185tlrr
noncomputable def c2185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 236521985) c2185tll c2185tlr
noncomputable def c2185trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xa34655fa38910140000e02ab108536d650abe55fa3895f4655fa389105db4f6555555db4f6555b55dd4dab195f899358329a3899358329b55db4f6555
noncomputable def c2185trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x449e7b2548689640076096001459c4466001509c44668d74010507e00005931c1600010931c16906c0000e020014000100e001568c100e449c007282e
noncomputable def c2185trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5526549171714) c2185trll c2185trlr
noncomputable def c2185trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x555e9b68d3eb55e9b68d3eaf552ba8936555cfb68d3eb55cfb68d3e5f89ac37906a389ac37906105cfb68cb6105e9b68cb6c5067b2b4d62f552ba8936
noncomputable def c2185trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x8d743a57f23c505935876b001592126238d743a57ea3449d93586ab5f45acac57ea345acac57e2f192bfc176af192bfc1760abdacac57e001438b2623
noncomputable def c2185trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9720585818446) c2185trrl c2185trrr
noncomputable def c2185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 724151005342) c2185trl c2185trr
noncomputable def c2185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5866343213849) c2185tl c2185tr
noncomputable def c2185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 2 7 0x8536d3daca4aea9b63ed99359ec9b2d0e95921207d09c16700105a3038b001c000), (unpackWindows 25 2 7 0x28e25f8a35d836a259b55d557af54bd5a3457d1bb22bc62f1aac4c5042af4eaaea8449c2a2105c2880014000), c2185t⟩
theorem c2185tlll_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tlll.values = true := by
  decide +kernel
theorem c2185tllr_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tllr.values = true := by
  decide +kernel
theorem c2185tll_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 724151484128) c2185tlll c2185tllr (by decide +kernel) c2185tlll_closed c2185tllr_closed
theorem c2185tlrl_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tlrl.values = true := by
  decide +kernel
theorem c2185tlrr_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tlrr.values = true := by
  decide +kernel
theorem c2185tlr_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 723838266525) c2185tlrl c2185tlrr (by decide +kernel) c2185tlrl_closed c2185tlrr_closed
theorem c2185tl_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 236521985) c2185tll c2185tlr (by decide +kernel) c2185tll_closed c2185tlr_closed
theorem c2185trll_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185trll.values = true := by
  decide +kernel
theorem c2185trlr_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185trlr.values = true := by
  decide +kernel
theorem c2185trl_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5526549171714) c2185trll c2185trlr (by decide +kernel) c2185trll_closed c2185trlr_closed
theorem c2185trrl_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185trrl.values = true := by
  decide +kernel
theorem c2185trrr_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185trrr.values = true := by
  decide +kernel
theorem c2185trr_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9720585818446) c2185trrl c2185trrr (by decide +kernel) c2185trrl_closed c2185trrr_closed
theorem c2185tr_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 724151005342) c2185trl c2185trr (by decide +kernel) c2185trl_closed c2185trr_closed
theorem c2185t_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5866343213849) c2185tl c2185tr (by decide +kernel) c2185tl_closed c2185tr_closed
noncomputable def c2185 : VerifiedNonhalting4 := ⟨c2185M,
  GhostNGram.check_neverHalts c2185M c2185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2185t_closed)⟩
noncomputable def c2186M : Machine 4 := unpackMachine4 1161029597
noncomputable def c2186tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c4c33130ff0cffc300c4c0fc033f00ff0000c00cf0003f0ccfc
noncomputable def c2186tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f340fcd30334cccd00f34cc0d30c340ff1003c403f130034cf0d
noncomputable def c2186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c2186tll c2186tlr
noncomputable def c2186trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3cb33f20fccb3f32cc3c83332cccc83c320c0cb3032cf0c80f32
noncomputable def c2186trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30ffcc0fce0ff3803f30c3383ccecffc8300e0f03833ce
noncomputable def c2186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2186trl c2186trr
noncomputable def c2186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2186tl c2186tr
noncomputable def c2186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2186t⟩
theorem c2186tll_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tll.values = true := by
  decide +kernel
theorem c2186tlr_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tlr.values = true := by
  decide +kernel
theorem c2186tl_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c2186tll c2186tlr (by decide +kernel) c2186tll_closed c2186tlr_closed
theorem c2186trl_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186trl.values = true := by
  decide +kernel
theorem c2186trr_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186trr.values = true := by
  decide +kernel
theorem c2186tr_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2186trl c2186trr (by decide +kernel) c2186trl_closed c2186trr_closed
theorem c2186t_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2186tl c2186tr (by decide +kernel) c2186tl_closed c2186tr_closed
noncomputable def c2186 : VerifiedNonhalting4 := ⟨c2186M,
  GhostNGram.check_neverHalts c2186M c2186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2186t_closed)⟩
noncomputable def c2187M : Machine 4 := unpackMachine4 1161037597
noncomputable def c2187tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc4c031330c4c331333f0c3fc000c003f0303f0cffc
noncomputable def c2187tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0c8c3cd03f34cfcd30334cccd03fc4030d03c3403cd
noncomputable def c2187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2187tll c2187tlr
noncomputable def c2187trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03b33f2cffc8300ecc3c80cf2ccccb3f32003cb3cf2
noncomputable def c2187trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff303ccc3f330cfcc0c330cf380fce0ff383333
noncomputable def c2187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c2187trl c2187trr
noncomputable def c2187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2187tl c2187tr
noncomputable def c2187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2187t⟩
theorem c2187tll_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187tll.values = true := by
  decide +kernel
theorem c2187tlr_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187tlr.values = true := by
  decide +kernel
theorem c2187tl_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2187tll c2187tlr (by decide +kernel) c2187tll_closed c2187tlr_closed
theorem c2187trl_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187trl.values = true := by
  decide +kernel
theorem c2187trr_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187trr.values = true := by
  decide +kernel
theorem c2187tr_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c2187trl c2187trr (by decide +kernel) c2187trl_closed c2187trr_closed
theorem c2187t_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2187tl c2187tr (by decide +kernel) c2187tl_closed c2187tr_closed
noncomputable def c2187 : VerifiedNonhalting4 := ⟨c2187M,
  GhostNGram.check_neverHalts c2187M c2187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2187t_closed)⟩
noncomputable def c2188M : Machine 4 := unpackMachine4 1161069597
noncomputable def c2188t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfce0cfcf30320c03830ce003c4c03d000c0c0fc300c403fd
noncomputable def c2188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2188t⟩
theorem c2188t_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188t.values = true := by
  decide +kernel
noncomputable def c2188 : VerifiedNonhalting4 := ⟨c2188M,
  GhostNGram.check_neverHalts c2188M c2188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2188t_closed)⟩
noncomputable def c2189M : Machine 4 := unpackMachine4 1161093597
noncomputable def c2189tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd300c400f103fc43ff0000c033f003fc0c0fc
noncomputable def c2189tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f30cf380fce0ff3b303230ff40ffd33ff4300e
noncomputable def c2189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2189tl c2189tr
noncomputable def c2189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2189t⟩
theorem c2189tl_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189tl.values = true := by
  decide +kernel
theorem c2189tr_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189tr.values = true := by
  decide +kernel
theorem c2189t_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2189tl c2189tr (by decide +kernel) c2189tl_closed c2189tr_closed
noncomputable def c2189 : VerifiedNonhalting4 := ⟨c2189M,
  GhostNGram.check_neverHalts c2189M c2189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2189t_closed)⟩
noncomputable def c2190M : Machine 4 := unpackMachine4 1161101597
noncomputable def c2190tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f1003c4f0f1fc3c4c031000c0c0fcf03f3c031
noncomputable def c2190tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f7c03d303f4fff1fcfc40ff10ffc7fff1
noncomputable def c2190tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c2190tll c2190tlr
noncomputable def c2190trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf38f0cefc338300e30ff7c3fdcc0cbf00e
noncomputable def c2190trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcc33f33cfccffcefcf380fce0ff3bffce
noncomputable def c2190tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c2190trl c2190trr
noncomputable def c2190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2190tl c2190tr
noncomputable def c2190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c2190t⟩
theorem c2190tll_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190tll.values = true := by
  decide +kernel
theorem c2190tlr_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190tlr.values = true := by
  decide +kernel
theorem c2190tl_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c2190tll c2190tlr (by decide +kernel) c2190tll_closed c2190tlr_closed
theorem c2190trl_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190trl.values = true := by
  decide +kernel
theorem c2190trr_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190trr.values = true := by
  decide +kernel
theorem c2190tr_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c2190trl c2190trr (by decide +kernel) c2190trl_closed c2190trr_closed
theorem c2190t_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2190tl c2190tr (by decide +kernel) c2190tl_closed c2190tr_closed
noncomputable def c2190 : VerifiedNonhalting4 := ⟨c2190M,
  GhostNGram.check_neverHalts c2190M c2190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2190t_closed)⟩
noncomputable def c2191M : Machine 4 := unpackMachine4 1161109597
noncomputable def c2191tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fd03ff40ff1303f403fd03ff0c031000c00ff0303f000f1
noncomputable def c2191tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc0fce0ff3833f30ffc8300ecc0c833f203fc833ce
noncomputable def c2191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2191tl c2191tr
noncomputable def c2191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2191t⟩
theorem c2191tl_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191tl.values = true := by
  decide +kernel
theorem c2191tr_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191tr.values = true := by
  decide +kernel
theorem c2191t_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2191tl c2191tr (by decide +kernel) c2191tl_closed c2191tr_closed
noncomputable def c2191 : VerifiedNonhalting4 := ⟨c2191M,
  GhostNGram.check_neverHalts c2191M c2191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2191t_closed)⟩
noncomputable def c2192M : Machine 4 := unpackMachine4 1161117597
noncomputable def c2192tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff4c0fd00ff4c3fd300c400f1000c00ff0303f00ff1
noncomputable def c2192tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff30ff3833f303fcc33cecc0c80ff20c0380fce
noncomputable def c2192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2192tl c2192tr
noncomputable def c2192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2192t⟩
theorem c2192tl_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192tl.values = true := by
  decide +kernel
theorem c2192tr_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192tr.values = true := by
  decide +kernel
theorem c2192t_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2192tl c2192tr (by decide +kernel) c2192tl_closed c2192tr_closed
noncomputable def c2192 : VerifiedNonhalting4 := ⟨c2192M,
  GhostNGram.check_neverHalts c2192M c2192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2192t_closed)⟩
noncomputable def c2193M : Machine 4 := unpackMachine4 10184965597
noncomputable def c2193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3103c70310cc73310ff33fc00c00fcc3f0ffc
noncomputable def c2193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3c3f3cfccff33fcbff230c8cf2f3c8c0e
noncomputable def c2193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2193tl c2193tr
noncomputable def c2193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2193t⟩
theorem c2193tl_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193tl.values = true := by
  decide +kernel
theorem c2193tr_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193tr.values = true := by
  decide +kernel
theorem c2193t_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2193tl c2193tr (by decide +kernel) c2193tl_closed c2193tr_closed
noncomputable def c2193 : VerifiedNonhalting4 := ⟨c2193M,
  GhostNGram.check_neverHalts c2193M c2193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2193t_closed)⟩
noncomputable def c2194M : Machine 4 := unpackMachine4 1033133297
noncomputable def c2194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc400c00c00f0c3c3031
noncomputable def c2194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333038ccef33b0cdffc700d0334c32
noncomputable def c2194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2194tl c2194tr
noncomputable def c2194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2194t⟩
theorem c2194tl_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194tl.values = true := by
  decide +kernel
theorem c2194tr_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194tr.values = true := by
  decide +kernel
theorem c2194t_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2194tl c2194tr (by decide +kernel) c2194tl_closed c2194tr_closed
noncomputable def c2194 : VerifiedNonhalting4 := ⟨c2194M,
  GhostNGram.check_neverHalts c2194M c2194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2194t_closed)⟩
noncomputable def c2195M : Machine 4 := unpackMachine4 1161133297
noncomputable def c2195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f100c000cc0c70f1
noncomputable def c2195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333038ccef3380f203370cd30cb0f2
noncomputable def c2195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2195tl c2195tr
noncomputable def c2195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2195t⟩
theorem c2195tl_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195tl.values = true := by
  decide +kernel
theorem c2195tr_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195tr.values = true := by
  decide +kernel
theorem c2195t_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2195tl c2195tr (by decide +kernel) c2195tl_closed c2195tr_closed
noncomputable def c2195 : VerifiedNonhalting4 := ⟨c2195M,
  GhostNGram.check_neverHalts c2195M c2195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2195t_closed)⟩
noncomputable def c2196M : Machine 4 := unpackMachine4 393133397
noncomputable def c2196t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0033033730320c038c031003c4000c000c03030c003000cd
noncomputable def c2196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c2196t⟩
theorem c2196t_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196t.values = true := by
  decide +kernel
noncomputable def c2196 : VerifiedNonhalting4 := ⟨c2196M,
  GhostNGram.check_neverHalts c2196M c2196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2196t_closed)⟩
noncomputable def c2197M : Machine 4 := unpackMachine4 1033133397
noncomputable def c2197tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c00cf0c33c030f0000c30030c03c330f0
noncomputable def c2197tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c4c031003c40cccc003000ccc03330ccc
noncomputable def c2197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c2197tll c2197tlr
noncomputable def c2197tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cccc03300ccc3cce0c33b30cecf338300e30f37303230334c3f130034c30d00f37300e
noncomputable def c2197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c2197tl c2197tr
noncomputable def c2197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2197t⟩
theorem c2197tll_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tll.values = true := by
  decide +kernel
theorem c2197tlr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tlr.values = true := by
  decide +kernel
theorem c2197tl_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c2197tll c2197tlr (by decide +kernel) c2197tll_closed c2197tlr_closed
theorem c2197tr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tr.values = true := by
  decide +kernel
theorem c2197t_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c2197tl c2197tr (by decide +kernel) c2197tl_closed c2197tr_closed
noncomputable def c2197 : VerifiedNonhalting4 := ⟨c2197M,
  GhostNGram.check_neverHalts c2197M c2197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2197t_closed)⟩
noncomputable def c2198M : Machine 4 := unpackMachine4 393133597
noncomputable def c2198tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f1033c7033c300c400f1cccc3003c000c003300ccc0033c
noncomputable def c2198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc33330c330eccc38c0c3cc0c8300e303340ccd33337300e
noncomputable def c2198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2198tl c2198tr
noncomputable def c2198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2198t⟩
theorem c2198tl_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198tl.values = true := by
  decide +kernel
theorem c2198tr_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198tr.values = true := by
  decide +kernel
theorem c2198t_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2198tl c2198tr (by decide +kernel) c2198tl_closed c2198tr_closed
noncomputable def c2198 : VerifiedNonhalting4 := ⟨c2198M,
  GhostNGram.check_neverHalts c2198M c2198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2198t_closed)⟩
noncomputable def c2199M : Machine 4 := unpackMachine4 1033133597
noncomputable def c2199tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c400f1c0ff00ffcc3ff3003cc03f00ff0000c033f00ffc003fc
noncomputable def c2199tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcccff30ff38c0f330fcf30320c0380fcd30334c3cd33f3433ce
noncomputable def c2199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2199tl c2199tr
noncomputable def c2199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2199t⟩
theorem c2199tl_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tl.values = true := by
  decide +kernel
theorem c2199tr_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tr.values = true := by
  decide +kernel
theorem c2199t_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2199tl c2199tr (by decide +kernel) c2199tl_closed c2199tr_closed
noncomputable def c2199 : VerifiedNonhalting4 := ⟨c2199M,
  GhostNGram.check_neverHalts c2199M c2199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2199t_closed)⟩
noncomputable def c2200M : Machine 4 := unpackMachine4 11913157217
noncomputable def c2200t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f000f0c03800033000c00cd30334c031000c03030003c73032
noncomputable def c2200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c2200t⟩
theorem c2200t_closed : every (GhostNGram.checkLocal c2200M c2200S 2) c2200t.values = true := by
  decide +kernel
noncomputable def c2200 : VerifiedNonhalting4 := ⟨c2200M,
  GhostNGram.check_neverHalts c2200M c2200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2200t_closed)⟩
noncomputable def c2201M : Machine 4 := unpackMachine4 20553157217
noncomputable def c2201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc703100c00f0c3c00f1
noncomputable def c2201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333bcce000cc32c0340cdc334c0e
noncomputable def c2201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2201tl c2201tr
noncomputable def c2201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2201t⟩
theorem c2201tl_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201tl.values = true := by
  decide +kernel
theorem c2201tr_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201tr.values = true := by
  decide +kernel
theorem c2201t_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2201tl c2201tr (by decide +kernel) c2201tl_closed c2201tr_closed
noncomputable def c2201 : VerifiedNonhalting4 := ⟨c2201M,
  GhostNGram.check_neverHalts c2201M c2201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2201t_closed)⟩
noncomputable def c2202M : Machine 4 := unpackMachine4 21193157217
noncomputable def c2202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f1c3c303100c0c3003c00f1
noncomputable def c2202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333bcce00ccc32c0340cdc334c0e
noncomputable def c2202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2202tl c2202tr
noncomputable def c2202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2202t⟩
theorem c2202tl_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tl.values = true := by
  decide +kernel
theorem c2202tr_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tr.values = true := by
  decide +kernel
theorem c2202t_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2202tl c2202tr (by decide +kernel) c2202tl_closed c2202tr_closed
noncomputable def c2202 : VerifiedNonhalting4 := ⟨c2202M,
  GhostNGram.check_neverHalts c2202M c2202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2202t_closed)⟩
noncomputable def c2203M : Machine 4 := unpackMachine4 21385157217
noncomputable def c2203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c0c40f100c00f0c3c30f1
noncomputable def c2203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03330cfc333038cce03370cd30cbcce
noncomputable def c2203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2203tl c2203tr
noncomputable def c2203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2203t⟩
theorem c2203tl_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203tl.values = true := by
  decide +kernel
theorem c2203tr_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203tr.values = true := by
  decide +kernel
theorem c2203t_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2203tl c2203tr (by decide +kernel) c2203tl_closed c2203tr_closed
noncomputable def c2203 : VerifiedNonhalting4 := ⟨c2203M,
  GhostNGram.check_neverHalts c2203M c2203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2203t_closed)⟩
noncomputable def c2204M : Machine 4 := unpackMachine4 23113157217
noncomputable def c2204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300dcfc4ff1ffc70f100c303103c43f1
noncomputable def c2204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333bcce000f0f2c334c3203c8c0e
noncomputable def c2204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2204tl c2204tr
noncomputable def c2204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2204t⟩
theorem c2204tl_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tl.values = true := by
  decide +kernel
theorem c2204tr_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tr.values = true := by
  decide +kernel
theorem c2204t_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2204tl c2204tr (by decide +kernel) c2204tl_closed c2204tr_closed
noncomputable def c2204 : VerifiedNonhalting4 := ⟨c2204M,
  GhostNGram.check_neverHalts c2204M c2204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2204t_closed)⟩
noncomputable def c2205M : Machine 4 := unpackMachine4 23753157217
noncomputable def c2205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0373f13fc7ff103c70f100c0c30c0c43f1
noncomputable def c2205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333bcce00cf0f2c334c3203c8c0e
noncomputable def c2205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2205tl c2205tr
noncomputable def c2205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2205t⟩
theorem c2205tl_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tl.values = true := by
  decide +kernel
theorem c2205tr_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tr.values = true := by
  decide +kernel
theorem c2205t_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2205tl c2205tr (by decide +kernel) c2205tl_closed c2205tr_closed
noncomputable def c2205 : VerifiedNonhalting4 := ⟨c2205M,
  GhostNGram.check_neverHalts c2205M c2205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2205t_closed)⟩
noncomputable def c2206M : Machine 4 := unpackMachine4 24713157217
noncomputable def c2206tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cd03334c0f1033c4ccf1cccc0c031000c003300ccc000f1
noncomputable def c2206tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fc0cfc0cc33330f003f0cc3b330ecc0c8300ecc038c0c3
noncomputable def c2206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c2206tl c2206tr
noncomputable def c2206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2206t⟩
theorem c2206tl_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206tl.values = true := by
  decide +kernel
theorem c2206tr_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206tr.values = true := by
  decide +kernel
theorem c2206t_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c2206tl c2206tr (by decide +kernel) c2206tl_closed c2206tr_closed
noncomputable def c2206 : VerifiedNonhalting4 := ⟨c2206M,
  GhostNGram.check_neverHalts c2206M c2206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2206t_closed)⟩
noncomputable def c2207M : Machine 4 := unpackMachine4 25353157217
noncomputable def c2207tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f37303230334c3cd03f34c031003c40ff0000c033f00ffc00ff1
noncomputable def c2207tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff0fffc03fc03ffc0ffc0ff333fccc0f30cf383fce30fcf003f
noncomputable def c2207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2207tl c2207tr
noncomputable def c2207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2207t⟩
theorem c2207tl_closed : every (GhostNGram.checkLocal c2207M c2207S 2) c2207tl.values = true := by
  decide +kernel
theorem c2207tr_closed : every (GhostNGram.checkLocal c2207M c2207S 2) c2207tr.values = true := by
  decide +kernel
theorem c2207t_closed : every (GhostNGram.checkLocal c2207M c2207S 2) c2207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2207tl c2207tr (by decide +kernel) c2207tl_closed c2207tr_closed
noncomputable def c2207 : VerifiedNonhalting4 := ⟨c2207M,
  GhostNGram.check_neverHalts c2207M c2207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2207t_closed)⟩
noncomputable def c2208M : Machine 4 := unpackMachine4 9173217
noncomputable def c2208tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c400f1303c73330000c003300ccc0c031
noncomputable def c2208tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3b300e0cc3b3032303340ccd33334300e
noncomputable def c2208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2208tl c2208tr
noncomputable def c2208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2208t⟩
theorem c2208tl_closed : every (GhostNGram.checkLocal c2208M c2208S 2) c2208tl.values = true := by
  decide +kernel
theorem c2208tr_closed : every (GhostNGram.checkLocal c2208M c2208S 2) c2208tr.values = true := by
  decide +kernel
theorem c2208t_closed : every (GhostNGram.checkLocal c2208M c2208S 2) c2208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2208tl c2208tr (by decide +kernel) c2208tl_closed c2208tr_closed
noncomputable def c2208 : VerifiedNonhalting4 := ⟨c2208M,
  GhostNGram.check_neverHalts c2208M c2208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2208t_closed)⟩
noncomputable def c2209M : Machine 4 := unpackMachine4 73197217
noncomputable def c2209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f133c7cf1cfc703103c40f000c3030c3c30f1
noncomputable def c2209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03fc0c303300fc03cc0fc0e3338c3203370cd303bcce
noncomputable def c2209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2209tl c2209tr
noncomputable def c2209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2209t⟩
theorem c2209tl_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209tl.values = true := by
  decide +kernel
theorem c2209tr_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209tr.values = true := by
  decide +kernel
theorem c2209t_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2209tl c2209tr (by decide +kernel) c2209tl_closed c2209tr_closed
noncomputable def c2209 : VerifiedNonhalting4 := ⟨c2209M,
  GhostNGram.check_neverHalts c2209M c2209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2209t_closed)⟩
noncomputable def c2210M : Machine 4 := unpackMachine4 137197217
noncomputable def c2210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0cc323038303c3c40cd00c303103c70cd
noncomputable def c2210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2210t⟩
theorem c2210t_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210t.values = true := by
  decide +kernel
noncomputable def c2210 : VerifiedNonhalting4 := ⟨c2210M,
  GhostNGram.check_neverHalts c2210M c2210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2210t_closed)⟩
noncomputable def c2211M : Machine 4 := unpackMachine4 201197217
noncomputable def c2211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc337ff1cfc4ff1c034cf1f3c40f100c3031c3c43f1
noncomputable def c2211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03fc0c303300fc03cc0fc0e333b0f230c80f2303bcce
noncomputable def c2211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2211tl c2211tr
noncomputable def c2211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2211t⟩
theorem c2211tl_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211tl.values = true := by
  decide +kernel
theorem c2211tr_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211tr.values = true := by
  decide +kernel
theorem c2211t_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2211tl c2211tr (by decide +kernel) c2211tl_closed c2211tr_closed
noncomputable def c2211 : VerifiedNonhalting4 := ⟨c2211M,
  GhostNGram.check_neverHalts c2211M c2211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2211t_closed)⟩
noncomputable def c2212M : Machine 4 := unpackMachine4 1545197217
noncomputable def c2212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c00f3c0c303cc0c0c330c80cdc3340f100c3031c3c4c0e
noncomputable def c2212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2212t⟩
theorem c2212t_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212t.values = true := by
  decide +kernel
noncomputable def c2212 : VerifiedNonhalting4 := ⟨c2212M,
  GhostNGram.check_neverHalts c2212M c2212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2212t_closed)⟩
noncomputable def c2213M : Machine 4 := unpackMachine4 7945197217
noncomputable def c2213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd33c7cf103340f100c3030c0c70f1
noncomputable def c2213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc0c0c3c30f303303bc0e0c0cf03
noncomputable def c2213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2213tl c2213tr
noncomputable def c2213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2213t⟩
theorem c2213tl_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213tl.values = true := by
  decide +kernel
theorem c2213tr_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213tr.values = true := by
  decide +kernel
theorem c2213t_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2213tl c2213tr (by decide +kernel) c2213tl_closed c2213tr_closed
noncomputable def c2213 : VerifiedNonhalting4 := ⟨c2213M,
  GhostNGram.check_neverHalts c2213M c2213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2213t_closed)⟩
noncomputable def c2214M : Machine 4 := unpackMachine4 14345197217
noncomputable def c2214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f030f0c3cc0cc0e0c0cf03c3370f1033703100c0c3003c4c32
noncomputable def c2214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2214t⟩
theorem c2214t_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214t.values = true := by
  decide +kernel
noncomputable def c2214 : VerifiedNonhalting4 := ⟨c2214M,
  GhostNGram.check_neverHalts c2214M c2214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2214t_closed)⟩
noncomputable def c2215M : Machine 4 := unpackMachine4 20745197217
noncomputable def c2215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc334c32c034ff1ffc40cd0fc40f1c3c70f000c00f0c0c73f1
noncomputable def c2215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c300fff03cc0cf03030cc03f00c003333bccec00c303
noncomputable def c2215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2215tl c2215tr
noncomputable def c2215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2215t⟩
theorem c2215tl_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tl.values = true := by
  decide +kernel
theorem c2215tr_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tr.values = true := by
  decide +kernel
theorem c2215t_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2215tl c2215tr (by decide +kernel) c2215tl_closed c2215tr_closed
noncomputable def c2215 : VerifiedNonhalting4 := ⟨c2215M,
  GhostNGram.check_neverHalts c2215M c2215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2215t_closed)⟩
noncomputable def c2216M : Machine 4 := unpackMachine4 393197237
noncomputable def c2216tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1300c400f1303c40c0c000c00330c0cc0cc0c
noncomputable def c2216tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0f330e0cc0f300e3033730320c038330e
noncomputable def c2216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2216tl c2216tr
noncomputable def c2216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2216t⟩
theorem c2216tl_closed : every (GhostNGram.checkLocal c2216M c2216S 2) c2216tl.values = true := by
  decide +kernel
theorem c2216tr_closed : every (GhostNGram.checkLocal c2216M c2216S 2) c2216tr.values = true := by
  decide +kernel
theorem c2216t_closed : every (GhostNGram.checkLocal c2216M c2216S 2) c2216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2216tl c2216tr (by decide +kernel) c2216tl_closed c2216tr_closed
noncomputable def c2216 : VerifiedNonhalting4 := ⟨c2216M,
  GhostNGram.check_neverHalts c2216M c2216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2216t_closed)⟩
noncomputable def c2217M : Machine 4 := unpackMachine4 393197257
noncomputable def c2217tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f34c3cd03f34cccd003c4c0cd00f340f3100cc4c331300c40030030c00c0c330c4cf31
noncomputable def c2217tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0c330303c0c300e0ffcb3ff20f03833f20f3cb3cf20c3cb3c32ccccb3f32cc3cb33f2
noncomputable def c2217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2217tl c2217tr
noncomputable def c2217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2217t⟩
theorem c2217tl_closed : every (GhostNGram.checkLocal c2217M c2217S 2) c2217tl.values = true := by
  decide +kernel
theorem c2217tr_closed : every (GhostNGram.checkLocal c2217M c2217S 2) c2217tr.values = true := by
  decide +kernel
theorem c2217t_closed : every (GhostNGram.checkLocal c2217M c2217S 2) c2217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2217tl c2217tr (by decide +kernel) c2217tl_closed c2217tr_closed
noncomputable def c2217 : VerifiedNonhalting4 := ⟨c2217M,
  GhostNGram.check_neverHalts c2217M c2217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2217t_closed)⟩
noncomputable def c2218M : Machine 4 := unpackMachine4 393197277
noncomputable def c2218tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cd303c40cf1333c4c031000c00c0c3303000f1
noncomputable def c2218tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0f330e0cc0f300e00ccb03320c038330e
noncomputable def c2218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2218tl c2218tr
noncomputable def c2218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2218t⟩
theorem c2218tl_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218tl.values = true := by
  decide +kernel
theorem c2218tr_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218tr.values = true := by
  decide +kernel
theorem c2218t_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2218tl c2218tr (by decide +kernel) c2218tl_closed c2218tr_closed
noncomputable def c2218 : VerifiedNonhalting4 := ⟨c2218M,
  GhostNGram.check_neverHalts c2218M c2218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2218t_closed)⟩
noncomputable def c2219M : Machine 4 := unpackMachine4 393197297
noncomputable def c2219tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfcdcc0c8cccd003c4c0cd30f34cc3130cc40c0c000c00c30300c4cf31
noncomputable def c2219tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c3f030f03803030cc0f33f2cffcb30f2ccccb3f32cf3c8300e
noncomputable def c2219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2219tl c2219tr
noncomputable def c2219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2219t⟩
theorem c2219tl_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219tl.values = true := by
  decide +kernel
theorem c2219tr_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219tr.values = true := by
  decide +kernel
theorem c2219t_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2219tl c2219tr (by decide +kernel) c2219tl_closed c2219tr_closed
noncomputable def c2219 : VerifiedNonhalting4 := ⟨c2219M,
  GhostNGram.check_neverHalts c2219M c2219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2219t_closed)⟩
noncomputable def c2220M : Machine 4 := unpackMachine4 393197337
noncomputable def c2220tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cd33f3400f130334cccd330c4c331000c00c0c300c4cf31
noncomputable def c2220tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0f3ff20c0383c0ecc3cb3cf2cf0cb3332cfccb33f2
noncomputable def c2220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2220tl c2220tr
noncomputable def c2220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2220t⟩
theorem c2220tl_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220tl.values = true := by
  decide +kernel
theorem c2220tr_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220tr.values = true := by
  decide +kernel
theorem c2220t_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2220tl c2220tr (by decide +kernel) c2220tl_closed c2220tr_closed
noncomputable def c2220 : VerifiedNonhalting4 := ⟨c2220M,
  GhostNGram.check_neverHalts c2220M c2220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2220t_closed)⟩
noncomputable def c2221M : Machine 4 := unpackMachine4 393197357
noncomputable def c2221tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f34cfcd3033400f100334cccd30cc4c031330c40c0c000c00c30000c4cf31
noncomputable def c2221tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0c3f030f03b3ff20c0380303cf3cb3f32cc3cb3c32cc0c83c32ccccb33f2
noncomputable def c2221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2221tl c2221tr
noncomputable def c2221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2221t⟩
theorem c2221tl_closed : every (GhostNGram.checkLocal c2221M c2221S 2) c2221tl.values = true := by
  decide +kernel
theorem c2221tr_closed : every (GhostNGram.checkLocal c2221M c2221S 2) c2221tr.values = true := by
  decide +kernel
theorem c2221t_closed : every (GhostNGram.checkLocal c2221M c2221S 2) c2221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2221tl c2221tr (by decide +kernel) c2221tl_closed c2221tr_closed
noncomputable def c2221 : VerifiedNonhalting4 := ⟨c2221M,
  GhostNGram.check_neverHalts c2221M c2221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2221t_closed)⟩
noncomputable def c2222M : Machine 4 := unpackMachine4 393197377
noncomputable def c2222tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f34003230334cccd30f34c33133cc4c031000c00c0c330c400f1
noncomputable def c2222tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0f3ff20c0383c0ecc3cb3cf2cf0cb3332cfccb33f2
noncomputable def c2222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2222tl c2222tr
noncomputable def c2222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2222t⟩
theorem c2222tl_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222tl.values = true := by
  decide +kernel
theorem c2222tr_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222tr.values = true := by
  decide +kernel
theorem c2222t_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2222tl c2222tr (by decide +kernel) c2222tl_closed c2222tr_closed
noncomputable def c2222 : VerifiedNonhalting4 := ⟨c2222M,
  GhostNGram.check_neverHalts c2222M c2222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2222t_closed)⟩
noncomputable def c2223M : Machine 4 := unpackMachine4 393197397
noncomputable def c2223tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f37303230334cccd30f34c33133cc4c031000c00c0c330c400f1
noncomputable def c2223tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0c300e0f0380003cf3cb33f2ccccb3f32cc3cb3ff2
noncomputable def c2223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2223tl c2223tr
noncomputable def c2223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2223t⟩
theorem c2223tl_closed : every (GhostNGram.checkLocal c2223M c2223S 2) c2223tl.values = true := by
  decide +kernel
theorem c2223tr_closed : every (GhostNGram.checkLocal c2223M c2223S 2) c2223tr.values = true := by
  decide +kernel
theorem c2223t_closed : every (GhostNGram.checkLocal c2223M c2223S 2) c2223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2223tl c2223tr (by decide +kernel) c2223tl_closed c2223tr_closed
noncomputable def c2223 : VerifiedNonhalting4 := ⟨c2223M,
  GhostNGram.check_neverHalts c2223M c2223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2223t_closed)⟩
noncomputable def c2224M : Machine 4 := unpackMachine4 393197437
noncomputable def c2224tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33334c3cd30334cf31003c40ccd330c40c3c300c43330000c00c300fcc0c331
noncomputable def c2224tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33030fc0c3c0ecffc8300e00c0f30f2cf3cb3332cc0cb3c32cfccb33f2
noncomputable def c2224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2224tl c2224tr
noncomputable def c2224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2224t⟩
theorem c2224tl_closed : every (GhostNGram.checkLocal c2224M c2224S 2) c2224tl.values = true := by
  decide +kernel
theorem c2224tr_closed : every (GhostNGram.checkLocal c2224M c2224S 2) c2224tr.values = true := by
  decide +kernel
theorem c2224t_closed : every (GhostNGram.checkLocal c2224M c2224S 2) c2224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2224tl c2224tr (by decide +kernel) c2224tl_closed c2224tr_closed
noncomputable def c2224 : VerifiedNonhalting4 := ⟨c2224M,
  GhostNGram.check_neverHalts c2224M c2224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2224t_closed)⟩
noncomputable def c2225M : Machine 4 := unpackMachine4 393197477
noncomputable def c2225tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f37303233334c0cd03334c3cd33cc4cc3130cc40c3c000c00c30300c400f1
noncomputable def c2225tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33030fc0c3c0ecffc8300e00c0f30f2cf3c83f320cccb3332cfccb33f2
noncomputable def c2225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2225tl c2225tr
noncomputable def c2225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2225t⟩
theorem c2225tl_closed : every (GhostNGram.checkLocal c2225M c2225S 2) c2225tl.values = true := by
  decide +kernel
theorem c2225tr_closed : every (GhostNGram.checkLocal c2225M c2225S 2) c2225tr.values = true := by
  decide +kernel
theorem c2225t_closed : every (GhostNGram.checkLocal c2225M c2225S 2) c2225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2225tl c2225tr (by decide +kernel) c2225tl_closed c2225tr_closed
noncomputable def c2225 : VerifiedNonhalting4 := ⟨c2225M,
  GhostNGram.check_neverHalts c2225M c2225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2225t_closed)⟩
noncomputable def c2226M : Machine 4 := unpackMachine4 393197497
noncomputable def c2226t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f30320c03800f1000c00c3c300c4c0cd
noncomputable def c2226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c2226t⟩
theorem c2226t_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226t.values = true := by
  decide +kernel
noncomputable def c2226 : VerifiedNonhalting4 := ⟨c2226M,
  GhostNGram.check_neverHalts c2226M c2226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2226t_closed)⟩
noncomputable def c2227M : Machine 4 := unpackMachine4 393197537
noncomputable def c2227tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc4cc3130cc40c3c000c000f0000f0c031
noncomputable def c2227tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f34c0cd33334c30d00fc4c00d33034cf0d
noncomputable def c2227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2227tll c2227tlr
noncomputable def c2227tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0c3c030cc0c3cce0f03830ce0c00f3ff2cf3cb33f2cfccb3032cf0cb3332cc3c8300e
noncomputable def c2227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2227tl c2227tr
noncomputable def c2227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2227t⟩
theorem c2227tll_closed : every (GhostNGram.checkLocal c2227M c2227S 2) c2227tll.values = true := by
  decide +kernel
theorem c2227tlr_closed : every (GhostNGram.checkLocal c2227M c2227S 2) c2227tlr.values = true := by
  decide +kernel
theorem c2227tl_closed : every (GhostNGram.checkLocal c2227M c2227S 2) c2227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2227tll c2227tlr (by decide +kernel) c2227tll_closed c2227tlr_closed
theorem c2227tr_closed : every (GhostNGram.checkLocal c2227M c2227S 2) c2227tr.values = true := by
  decide +kernel
theorem c2227t_closed : every (GhostNGram.checkLocal c2227M c2227S 2) c2227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2227tl c2227tr (by decide +kernel) c2227tl_closed c2227tr_closed
noncomputable def c2227 : VerifiedNonhalting4 := ⟨c2227M,
  GhostNGram.check_neverHalts c2227M c2227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2227t_closed)⟩
noncomputable def c2228M : Machine 4 := unpackMachine4 393197557
noncomputable def c2228tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cd33f3400f130334cccd330c4c331000c00c3c300c4cf31
noncomputable def c2228tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0f3ff20c0383c0ecc3cb3cf2cf0cb3332cfccb33f2
noncomputable def c2228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2228tl c2228tr
noncomputable def c2228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2228t⟩
theorem c2228tl_closed : every (GhostNGram.checkLocal c2228M c2228S 2) c2228tl.values = true := by
  decide +kernel
theorem c2228tr_closed : every (GhostNGram.checkLocal c2228M c2228S 2) c2228tr.values = true := by
  decide +kernel
theorem c2228t_closed : every (GhostNGram.checkLocal c2228M c2228S 2) c2228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2228tl c2228tr (by decide +kernel) c2228tl_closed c2228tr_closed
noncomputable def c2228 : VerifiedNonhalting4 := ⟨c2228M,
  GhostNGram.check_neverHalts c2228M c2228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2228t_closed)⟩
noncomputable def c2229M : Machine 4 := unpackMachine4 393197577
noncomputable def c2229tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4c33133cc4c031000c0003c030f0cc31
noncomputable def c2229tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f34cccd30f34cf0d30034cc0d30c34c0cd
noncomputable def c2229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c2229tll c2229tlr
noncomputable def c2229tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0c3c030cc0c3cce0f03830ce0c00f3ff2cf3cb33f2003cb3c32ccccb3f32cc3c8300e
noncomputable def c2229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2229tl c2229tr
noncomputable def c2229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2229t⟩
theorem c2229tll_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229tll.values = true := by
  decide +kernel
theorem c2229tlr_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229tlr.values = true := by
  decide +kernel
theorem c2229tl_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c2229tll c2229tlr (by decide +kernel) c2229tll_closed c2229tlr_closed
theorem c2229tr_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229tr.values = true := by
  decide +kernel
theorem c2229t_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2229tl c2229tr (by decide +kernel) c2229tl_closed c2229tr_closed
noncomputable def c2229 : VerifiedNonhalting4 := ⟨c2229M,
  GhostNGram.check_neverHalts c2229M c2229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2229t_closed)⟩
noncomputable def c2230M : Machine 4 := unpackMachine4 393197597
noncomputable def c2230tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1003c4c0f130cc4c031330c4cf3100cf00c3c330f0003c000c00330300f0c33c
noncomputable def c2230tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccccb3f32cc0c8c3cd33f373c3230334c30d33c34c00d30fc4cff133034cccd
noncomputable def c2230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2230tll c2230tlr
noncomputable def c2230trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf33b33cecfc3b330e0fc3b30cecf03b300e0f03b3ff2cf3cb33f20c038330e
noncomputable def c2230trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf30f3cc3cc30c00c30c30c0cc30fc0c3303ccc0c3c030c00f3003cf00f3f03
noncomputable def c2230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c2230trl c2230trr
noncomputable def c2230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2230tl c2230tr
noncomputable def c2230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2230t⟩
theorem c2230tll_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230tll.values = true := by
  decide +kernel
theorem c2230tlr_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230tlr.values = true := by
  decide +kernel
theorem c2230tl_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2230tll c2230tlr (by decide +kernel) c2230tll_closed c2230tlr_closed
theorem c2230trl_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230trl.values = true := by
  decide +kernel
theorem c2230trr_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230trr.values = true := by
  decide +kernel
theorem c2230tr_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c2230trl c2230trr (by decide +kernel) c2230trl_closed c2230trr_closed
theorem c2230t_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2230tl c2230tr (by decide +kernel) c2230tl_closed c2230tr_closed
noncomputable def c2230 : VerifiedNonhalting4 := ⟨c2230M,
  GhostNGram.check_neverHalts c2230M c2230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2230t_closed)⟩
noncomputable def c2231M : Machine 4 := unpackMachine4 457197217
noncomputable def c2231tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c8c3cd33f340ccd00334c0cd3333400f130cc4cf31030c40030000c4c031330c40c0d
noncomputable def c2231tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0c03030cc0c3c0ecffc8300e0000f3cf2cfccb30f2cccc83c32cf0c833320fccb33f2
noncomputable def c2231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2231tl c2231tr
noncomputable def c2231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2231t⟩
theorem c2231tl_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231tl.values = true := by
  decide +kernel
theorem c2231tr_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231tr.values = true := by
  decide +kernel
theorem c2231t_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2231tl c2231tr (by decide +kernel) c2231tl_closed c2231tr_closed
noncomputable def c2231 : VerifiedNonhalting4 := ⟨c2231M,
  GhostNGram.check_neverHalts c2231M c2231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2231t_closed)⟩
noncomputable def c2232M : Machine 4 := unpackMachine4 521197217
noncomputable def c2232tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c8cfcdcc0c8c3cd3333403cd03f3400f103cc4cf3100cc40030300c4cc3130cc4c0cd
noncomputable def c2232tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0c330303c0c0c0ecffc8300e0f03b33f2cf3c833f2cc3cb3332cfcc830f20f3c83ff2
noncomputable def c2232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2232tl c2232tr
noncomputable def c2232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2232t⟩
theorem c2232tl_closed : every (GhostNGram.checkLocal c2232M c2232S 2) c2232tl.values = true := by
  decide +kernel
theorem c2232tr_closed : every (GhostNGram.checkLocal c2232M c2232S 2) c2232tr.values = true := by
  decide +kernel
theorem c2232t_closed : every (GhostNGram.checkLocal c2232M c2232S 2) c2232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2232tl c2232tr (by decide +kernel) c2232tl_closed c2232tr_closed
noncomputable def c2232 : VerifiedNonhalting4 := ⟨c2232M,
  GhostNGram.check_neverHalts c2232M c2232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2232t_closed)⟩
noncomputable def c2233M : Machine 4 := unpackMachine4 8265197217
noncomputable def c2233tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfcdcc0c8c0cd33334c3cd30cc4cf31000c0c031330c400f1
noncomputable def c2233tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f030303c300e0f0383303cf3cb33f2ccccb3f32cc3cb3ff2
noncomputable def c2233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2233tl c2233tr
noncomputable def c2233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2233t⟩
theorem c2233tl_closed : every (GhostNGram.checkLocal c2233M c2233S 2) c2233tl.values = true := by
  decide +kernel
theorem c2233tr_closed : every (GhostNGram.checkLocal c2233M c2233S 2) c2233tr.values = true := by
  decide +kernel
theorem c2233t_closed : every (GhostNGram.checkLocal c2233M c2233S 2) c2233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2233tl c2233tr (by decide +kernel) c2233tl_closed c2233tr_closed
noncomputable def c2233 : VerifiedNonhalting4 := ⟨c2233M,
  GhostNGram.check_neverHalts c2233M c2233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2233t_closed)⟩
noncomputable def c2234M : Machine 4 := unpackMachine4 21065197217
noncomputable def c2234tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc4cf31003c4cc31000c000f0300c4c331
noncomputable def c2234tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c8c3cd33f34c0cd33034c30d33c34cccd
noncomputable def c2234tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c2234tll c2234tlr
noncomputable def c2234tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc3f03000fc3c030f33830030cc0c3c0ecffc8300ecf3cb3332cfccb30f2ccfc830ce
noncomputable def c2234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2234tl c2234tr
noncomputable def c2234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2234t⟩
theorem c2234tll_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234tll.values = true := by
  decide +kernel
theorem c2234tlr_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234tlr.values = true := by
  decide +kernel
theorem c2234tl_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c2234tll c2234tlr (by decide +kernel) c2234tll_closed c2234tlr_closed
theorem c2234tr_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234tr.values = true := by
  decide +kernel
theorem c2234t_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2234tl c2234tr (by decide +kernel) c2234tl_closed c2234tr_closed
noncomputable def c2234 : VerifiedNonhalting4 := ⟨c2234M,
  GhostNGram.check_neverHalts c2234M c2234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2234t_closed)⟩
noncomputable def c2235M : Machine 4 := unpackMachine4 8393197217
noncomputable def c2235tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30334cccd330c4cf31003c4f3f03ffc0f0f0000c00c303f3c0c031
noncomputable def c2235tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc0f0f0c0383c0e0cccf3f32ccfcb303233f343fcdcf0cb3ff2
noncomputable def c2235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c2235tl c2235tr
noncomputable def c2235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2235t⟩
theorem c2235tl_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235tl.values = true := by
  decide +kernel
theorem c2235tr_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235tr.values = true := by
  decide +kernel
theorem c2235t_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c2235tl c2235tr (by decide +kernel) c2235tl_closed c2235tr_closed
noncomputable def c2235 : VerifiedNonhalting4 := ⟨c2235M,
  GhostNGram.check_neverHalts c2235M c2235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2235t_closed)⟩
noncomputable def c2236M : Machine 4 := unpackMachine4 21193197217
noncomputable def c2236tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc30d33c3403f1300c400f130034f0f0033c0f330000c0f0303fcc0fcf0
noncomputable def c2236tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc0f3f0c0cc3c330cccc300e0c33833cd0c3343ccdcc0c83cce
noncomputable def c2236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2236tl c2236tr
noncomputable def c2236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c2236t⟩
theorem c2236tl_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236tl.values = true := by
  decide +kernel
theorem c2236tr_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236tr.values = true := by
  decide +kernel
theorem c2236t_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2236tl c2236tr (by decide +kernel) c2236tl_closed c2236tr_closed
noncomputable def c2236 : VerifiedNonhalting4 := ⟨c2236M,
  GhostNGram.check_neverHalts c2236M c2236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2236t_closed)⟩
noncomputable def c2237M : Machine 4 := unpackMachine4 777197217
noncomputable def c2237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccccf33f038c3230383330334cf1f3c40f100c3031c3c70cd
noncomputable def c2237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2237t⟩
theorem c2237t_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237t.values = true := by
  decide +kernel
noncomputable def c2237 : VerifiedNonhalting4 := ⟨c2237M,
  GhostNGram.check_neverHalts c2237M c2237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2237t_closed)⟩
noncomputable def c2238M : Machine 4 := unpackMachine4 8521197217
noncomputable def c2238tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3730323333433cd33f34cf31003c4c031000c00c30330c4c0cd
noncomputable def c2238tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc0f0f0c0383c0e0ccccf3f2cffc8fcf2cfcc8f0f2ccfc8fff2
noncomputable def c2238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2238tl c2238tr
noncomputable def c2238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2238t⟩
theorem c2238tl_closed : every (GhostNGram.checkLocal c2238M c2238S 2) c2238tl.values = true := by
  decide +kernel
theorem c2238tr_closed : every (GhostNGram.checkLocal c2238M c2238S 2) c2238tr.values = true := by
  decide +kernel
theorem c2238t_closed : every (GhostNGram.checkLocal c2238M c2238S 2) c2238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2238tl c2238tr (by decide +kernel) c2238tl_closed c2238tr_closed
noncomputable def c2238 : VerifiedNonhalting4 := ⟨c2238M,
  GhostNGram.check_neverHalts c2238M c2238S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2238t_closed)⟩
noncomputable def c2239M : Machine 4 := unpackMachine4 21321197217
noncomputable def c2239tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cdcc0c830cd33c34c0cd0f33403f130034c031000c00cf0003c4c30d
noncomputable def c2239tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc0f3f0c0cc3c330cccc300e0c338f0f23ccc8ff323f3c83cce
noncomputable def c2239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2239tl c2239tr
noncomputable def c2239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c2239t⟩
theorem c2239tl_closed : every (GhostNGram.checkLocal c2239M c2239S 2) c2239tl.values = true := by
  decide +kernel
theorem c2239tr_closed : every (GhostNGram.checkLocal c2239M c2239S 2) c2239tr.values = true := by
  decide +kernel
theorem c2239t_closed : every (GhostNGram.checkLocal c2239M c2239S 2) c2239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2239tl c2239tr (by decide +kernel) c2239tl_closed c2239tr_closed
noncomputable def c2239 : VerifiedNonhalting4 := ⟨c2239M,
  GhostNGram.check_neverHalts c2239M c2239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2239t_closed)⟩
noncomputable def c2240M : Machine 4 := unpackMachine4 2185197217
noncomputable def c2240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd33c7cf103340f100c3030c0c70f1
noncomputable def c2240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffccccf3f3cf333303bc0e0cccf33
noncomputable def c2240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2240tl c2240tr
noncomputable def c2240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2240t⟩
theorem c2240tl_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tl.values = true := by
  decide +kernel
theorem c2240tr_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tr.values = true := by
  decide +kernel
theorem c2240t_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2240tl c2240tr (by decide +kernel) c2240tl_closed c2240tr_closed
noncomputable def c2240 : VerifiedNonhalting4 := ⟨c2240M,
  GhostNGram.check_neverHalts c2240M c2240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2240t_closed)⟩
noncomputable def c2241M : Machine 4 := unpackMachine4 1033197237
noncomputable def c2241t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcccc30ce0c0cf303230034c0cd0c03800f103330c03100c300030003c0000c0033003f1
noncomputable def c2241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c2241t⟩
theorem c2241t_closed : every (GhostNGram.checkLocal c2241M c2241S 2) c2241t.values = true := by
  decide +kernel
noncomputable def c2241 : VerifiedNonhalting4 := ⟨c2241M,
  GhostNGram.check_neverHalts c2241M c2241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2241t_closed)⟩
noncomputable def c2242M : Machine 4 := unpackMachine4 1033197257
noncomputable def c2242tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc4c33133cc400f103330c031000c000f000330cc31
noncomputable def c2242tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccd03c34cf0d30334030d300340c0d33034c30d
noncomputable def c2242tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c2242tll c2242tlr
noncomputable def c2242trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff2cc3cb3cf2ccfcb333233f373032cf0cb3f32
noncomputable def c2242trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33030cc3c330cccc00330f03830ce0f3383033
noncomputable def c2242tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2242trl c2242trr
noncomputable def c2242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c2242tl c2242tr
noncomputable def c2242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2242t⟩
theorem c2242tll_closed : every (GhostNGram.checkLocal c2242M c2242S 2) c2242tll.values = true := by
  decide +kernel
theorem c2242tlr_closed : every (GhostNGram.checkLocal c2242M c2242S 2) c2242tlr.values = true := by
  decide +kernel
theorem c2242tl_closed : every (GhostNGram.checkLocal c2242M c2242S 2) c2242tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c2242tll c2242tlr (by decide +kernel) c2242tll_closed c2242tlr_closed
theorem c2242trl_closed : every (GhostNGram.checkLocal c2242M c2242S 2) c2242trl.values = true := by
  decide +kernel
theorem c2242trr_closed : every (GhostNGram.checkLocal c2242M c2242S 2) c2242trr.values = true := by
  decide +kernel
theorem c2242tr_closed : every (GhostNGram.checkLocal c2242M c2242S 2) c2242tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2242trl c2242trr (by decide +kernel) c2242trl_closed c2242trr_closed
theorem c2242t_closed : every (GhostNGram.checkLocal c2242M c2242S 2) c2242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c2242tl c2242tr (by decide +kernel) c2242tl_closed c2242tr_closed
noncomputable def c2242 : VerifiedNonhalting4 := ⟨c2242M,
  GhostNGram.check_neverHalts c2242M c2242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2242t_closed)⟩
noncomputable def c2243M : Machine 4 := unpackMachine4 1033197277
noncomputable def c2243t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333cc0c8300e00c3800f1000c00ccc300c4c0cd
noncomputable def c2243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c2243t⟩
theorem c2243t_closed : every (GhostNGram.checkLocal c2243M c2243S 2) c2243t.values = true := by
  decide +kernel
noncomputable def c2243 : VerifiedNonhalting4 := ⟨c2243M,
  GhostNGram.check_neverHalts c2243M c2243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2243t_closed)⟩
noncomputable def c2244M : Machine 4 := unpackMachine4 1033197337
noncomputable def c2244tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f133cc400f1330c4cccc300c4c331303300cf0003303330000c00330cccc00ccc
noncomputable def c2244tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f37303233334c0cd03334c3cd30c34c00d33034c3f1333c403f133fc4cf0d
noncomputable def c2244tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2244tll c2244tlr
noncomputable def c2244trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3b3f0e0cc383c0ecf03b330e0c03b33f2cffcb30f2ccccb3f32cf3cb300e
noncomputable def c2244trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf3f330cccf3c3300ccf3333cc0cf3fce0c0cf3ccecc3383cceccf383c33
noncomputable def c2244tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c2244trl c2244trr
noncomputable def c2244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2244tl c2244tr
noncomputable def c2244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2244t⟩
theorem c2244tll_closed : every (GhostNGram.checkLocal c2244M c2244S 2) c2244tll.values = true := by
  decide +kernel
theorem c2244tlr_closed : every (GhostNGram.checkLocal c2244M c2244S 2) c2244tlr.values = true := by
  decide +kernel
theorem c2244tl_closed : every (GhostNGram.checkLocal c2244M c2244S 2) c2244tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2244tll c2244tlr (by decide +kernel) c2244tll_closed c2244tlr_closed
theorem c2244trl_closed : every (GhostNGram.checkLocal c2244M c2244S 2) c2244trl.values = true := by
  decide +kernel
theorem c2244trr_closed : every (GhostNGram.checkLocal c2244M c2244S 2) c2244trr.values = true := by
  decide +kernel
theorem c2244tr_closed : every (GhostNGram.checkLocal c2244M c2244S 2) c2244tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c2244trl c2244trr (by decide +kernel) c2244trl_closed c2244trr_closed
theorem c2244t_closed : every (GhostNGram.checkLocal c2244M c2244S 2) c2244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2244tl c2244tr (by decide +kernel) c2244tl_closed c2244tr_closed
noncomputable def c2244 : VerifiedNonhalting4 := ⟨c2244M,
  GhostNGram.check_neverHalts c2244M c2244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2244t_closed)⟩
noncomputable def c2245M : Machine 4 := unpackMachine4 1033197357
noncomputable def c2245tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf31330c4033130cc40ccc000c00cf000330c031
noncomputable def c2245tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cd30334cccd00f34c30d00fc4c00d33034cf0d
noncomputable def c2245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2245tll c2245tlr
noncomputable def c2245trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f2cc3c83cf2cf3cb3f32cc0cb3c32cccc830f2
noncomputable def c2245trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f330f0cc333303ccc3cce0c0383c0e0c3383033
noncomputable def c2245tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c2245trl c2245trr
noncomputable def c2245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2245tl c2245tr
noncomputable def c2245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2245t⟩
theorem c2245tll_closed : every (GhostNGram.checkLocal c2245M c2245S 2) c2245tll.values = true := by
  decide +kernel
theorem c2245tlr_closed : every (GhostNGram.checkLocal c2245M c2245S 2) c2245tlr.values = true := by
  decide +kernel
theorem c2245tl_closed : every (GhostNGram.checkLocal c2245M c2245S 2) c2245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2245tll c2245tlr (by decide +kernel) c2245tll_closed c2245tlr_closed
theorem c2245trl_closed : every (GhostNGram.checkLocal c2245M c2245S 2) c2245trl.values = true := by
  decide +kernel
theorem c2245trr_closed : every (GhostNGram.checkLocal c2245M c2245S 2) c2245trr.values = true := by
  decide +kernel
theorem c2245tr_closed : every (GhostNGram.checkLocal c2245M c2245S 2) c2245tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c2245trl c2245trr (by decide +kernel) c2245trl_closed c2245trr_closed
theorem c2245t_closed : every (GhostNGram.checkLocal c2245M c2245S 2) c2245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2245tl c2245tr (by decide +kernel) c2245tl_closed c2245tr_closed
noncomputable def c2245 : VerifiedNonhalting4 := ⟨c2245M,
  GhostNGram.check_neverHalts c2245M c2245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2245t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c2246M : Machine 4 := unpackMachine4 1033197377
noncomputable def c2246tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c4ccf1003c4c33133cc4c0f1300c40ccc3333000cc000c00cf030330cc31
noncomputable def c2246tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0c8033233f34cccd30f37303230334c30d33c34c00d30fc4cff1330340ccd
noncomputable def c2246tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c2246tll c2246tlr
noncomputable def c2246trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3b3f0e0cc383c0ecf03b330e0c03b33f2cffcb30f2ccccb3f32cf3cb300e
noncomputable def c2246trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf3f330cccf3c3300ccf3333cc0cf3fce0c0cf3ccecc3383cceccf383c33
noncomputable def c2246tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c2246trl c2246trr
noncomputable def c2246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c2246tl c2246tr
noncomputable def c2246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2246t⟩
theorem c2246tll_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tll.values = true := by
  decide +kernel
theorem c2246tlr_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tlr.values = true := by
  decide +kernel
theorem c2246tl_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c2246tll c2246tlr (by decide +kernel) c2246tll_closed c2246tlr_closed
theorem c2246trl_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246trl.values = true := by
  decide +kernel
theorem c2246trr_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246trr.values = true := by
  decide +kernel
theorem c2246tr_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c2246trl c2246trr (by decide +kernel) c2246trl_closed c2246trr_closed
theorem c2246t_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c2246tl c2246tr (by decide +kernel) c2246tl_closed c2246tr_closed
noncomputable def c2246 : VerifiedNonhalting4 := ⟨c2246M,
  GhostNGram.check_neverHalts c2246M c2246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2246t_closed)⟩
noncomputable def c2247M : Machine 4 := unpackMachine4 1033197397
noncomputable def c2247tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc4cc3130cc40ccc000c00cf000330c031
noncomputable def c2247tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f34c0cd33334c30d00fc4c00d33034cf0d
noncomputable def c2247tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2247tll c2247tlr
noncomputable def c2247trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcb3cf2ccfcb3f32cc0cb3c32ccccb30f2
noncomputable def c2247trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc03330cccc30330f03830ce0f3383c33
noncomputable def c2247tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2247trl c2247trr
noncomputable def c2247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2247tl c2247tr
noncomputable def c2247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2247t⟩
theorem c2247tll_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247tll.values = true := by
  decide +kernel
theorem c2247tlr_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247tlr.values = true := by
  decide +kernel
theorem c2247tl_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2247tll c2247tlr (by decide +kernel) c2247tll_closed c2247tlr_closed
theorem c2247trl_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247trl.values = true := by
  decide +kernel
theorem c2247trr_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247trr.values = true := by
  decide +kernel
theorem c2247tr_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2247trl c2247trr (by decide +kernel) c2247trl_closed c2247trr_closed
theorem c2247t_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2247tl c2247tr (by decide +kernel) c2247tl_closed c2247tr_closed
noncomputable def c2247 : VerifiedNonhalting4 := ⟨c2247M,
  GhostNGram.check_neverHalts c2247M c2247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2247t_closed)⟩
noncomputable def c2248M : Machine 4 := unpackMachine4 1033197477
noncomputable def c2248t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccf33330cc38300ecc03b330e3033400f1303c4ccfc000c00cfc300c73032
noncomputable def c2248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2248t⟩
theorem c2248t_closed : every (GhostNGram.checkLocal c2248M c2248S 2) c2248t.values = true := by
  decide +kernel
noncomputable def c2248 : VerifiedNonhalting4 := ⟨c2248M,
  GhostNGram.check_neverHalts c2248M c2248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2248t_closed)⟩
noncomputable def c2249M : Machine 4 := unpackMachine4 1033197537
noncomputable def c2249t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3833333333730320c03800f103fc40cfc000c003f0300c4c0cd
noncomputable def c2249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c2249t⟩
theorem c2249t_closed : every (GhostNGram.checkLocal c2249M c2249S 2) c2249t.values = true := by
  decide +kernel
noncomputable def c2249 : VerifiedNonhalting4 := ⟨c2249M,
  GhostNGram.check_neverHalts c2249M c2249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2249t_closed)⟩
noncomputable def c2250M : Machine 4 := unpackMachine4 1033197557
noncomputable def c2250tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30f34c0cd33334c30d30034cc0d33c3400f130cc4cf31300c40030003f00cfc330c403f1
noncomputable def c2250tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccc3c330cccc3cce0f03830ce0c0cf3ff2cf3cb33f2cfccb3032cf0cb3332cc3c8300e
noncomputable def c2250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2250tl c2250tr
noncomputable def c2250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2250t⟩
theorem c2250tl_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250tl.values = true := by
  decide +kernel
theorem c2250tr_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250tr.values = true := by
  decide +kernel
theorem c2250t_closed : every (GhostNGram.checkLocal c2250M c2250S 2) c2250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2250tl c2250tr (by decide +kernel) c2250tl_closed c2250tr_closed
noncomputable def c2250 : VerifiedNonhalting4 := ⟨c2250M,
  GhostNGram.check_neverHalts c2250M c2250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2250t_closed)⟩
noncomputable def c2251M : Machine 4 := unpackMachine4 1033197577
noncomputable def c2251t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf383333cc0c803f20c0380ff130334c031000c00cfc003c4cccd
noncomputable def c2251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c2251t⟩
theorem c2251t_closed : every (GhostNGram.checkLocal c2251M c2251S 2) c2251t.values = true := by
  decide +kernel
noncomputable def c2251 : VerifiedNonhalting4 := ⟨c2251M,
  GhostNGram.check_neverHalts c2251M c2251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2251t_closed)⟩
noncomputable def c2252M : Machine 4 := unpackMachine4 1033197597
noncomputable def c2252tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333340ff130334c031000c00ff0033f000f1
noncomputable def c2252tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc33330fccc33ce33f3730320c0383fce
noncomputable def c2252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c2252tl c2252tr
noncomputable def c2252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2252t⟩
theorem c2252tl_closed : every (GhostNGram.checkLocal c2252M c2252S 2) c2252tl.values = true := by
  decide +kernel
theorem c2252tr_closed : every (GhostNGram.checkLocal c2252M c2252S 2) c2252tr.values = true := by
  decide +kernel
theorem c2252t_closed : every (GhostNGram.checkLocal c2252M c2252S 2) c2252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c2252tl c2252tr (by decide +kernel) c2252tl_closed c2252tr_closed
noncomputable def c2252 : VerifiedNonhalting4 := ⟨c2252M,
  GhostNGram.check_neverHalts c2252M c2252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2252t_closed)⟩
noncomputable def c2253M : Machine 4 := unpackMachine4 1097197217
noncomputable def c2253tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3334ccf130334c0f1000c0c031003c40cf1
noncomputable def c2253tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccccc03330cccc330ecc0c8300ecc03b330e
noncomputable def c2253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c2253tl c2253tr
noncomputable def c2253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2253t⟩
theorem c2253tl_closed : every (GhostNGram.checkLocal c2253M c2253S 2) c2253tl.values = true := by
  decide +kernel
theorem c2253tr_closed : every (GhostNGram.checkLocal c2253M c2253S 2) c2253tr.values = true := by
  decide +kernel
theorem c2253t_closed : every (GhostNGram.checkLocal c2253M c2253S 2) c2253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c2253tl c2253tr (by decide +kernel) c2253tl_closed c2253tr_closed
noncomputable def c2253 : VerifiedNonhalting4 := ⟨c2253M,
  GhostNGram.check_neverHalts c2253M c2253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2253t_closed)⟩
noncomputable def c2254M : Machine 4 := unpackMachine4 1161197217
noncomputable def c2254tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303403f100034c00d30cc4cf31000c0c031330c400f1
noncomputable def c2254tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303233334c3cd33f34cf0d00c34c30d03c34c0cd
noncomputable def c2254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c2254tll c2254tlr
noncomputable def c2254trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0eccfcb3ff20c03b30f2ccccb3f32003cb3cf2
noncomputable def c2254trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33030cc3c330cccc00330c3380cce0f3383033
noncomputable def c2254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c2254trl c2254trr
noncomputable def c2254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2254tl c2254tr
noncomputable def c2254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2254t⟩
theorem c2254tll_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254tll.values = true := by
  decide +kernel
theorem c2254tlr_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254tlr.values = true := by
  decide +kernel
theorem c2254tl_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c2254tll c2254tlr (by decide +kernel) c2254tll_closed c2254tlr_closed
theorem c2254trl_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254trl.values = true := by
  decide +kernel
theorem c2254trr_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254trr.values = true := by
  decide +kernel
theorem c2254tr_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c2254trl c2254trr (by decide +kernel) c2254trl_closed c2254trr_closed
theorem c2254t_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2254tl c2254tr (by decide +kernel) c2254tl_closed c2254tr_closed
noncomputable def c2254 : VerifiedNonhalting4 := ⟨c2254M,
  GhostNGram.check_neverHalts c2254M c2254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2254t_closed)⟩
noncomputable def c2255M : Machine 4 := unpackMachine4 8905197217
noncomputable def c2255tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3334cccd033c4ccf130334c031003c43330000c00330cccc0c0f1
noncomputable def c2255tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333ccccf033cc03f303fcc03330cccc330e0c03b300eccc3b3333
noncomputable def c2255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2255tl c2255tr
noncomputable def c2255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xcc3300), c2255t⟩
theorem c2255tl_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255tl.values = true := by
  decide +kernel
theorem c2255tr_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255tr.values = true := by
  decide +kernel
theorem c2255t_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2255tl c2255tr (by decide +kernel) c2255tl_closed c2255tr_closed
noncomputable def c2255 : VerifiedNonhalting4 := ⟨c2255M,
  GhostNGram.check_neverHalts c2255M c2255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2255t_closed)⟩
noncomputable def c2256M : Machine 4 := unpackMachine4 21705197217
noncomputable def c2256t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc0cffcc0c8300e0cf380ff130334c031000c003f0003c4cccd
noncomputable def c2256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c2256t⟩
theorem c2256t_closed : every (GhostNGram.checkLocal c2256M c2256S 2) c2256t.values = true := by
  decide +kernel
noncomputable def c2256 : VerifiedNonhalting4 := ⟨c2256M,
  GhostNGram.check_neverHalts c2256M c2256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2256t_closed)⟩
noncomputable def c2257M : Machine 4 := unpackMachine4 7689213397
noncomputable def c2257t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc00f303f730320c038c031003c4300c000c03030cc03000fd
noncomputable def c2257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c2257t⟩
theorem c2257t_closed : every (GhostNGram.checkLocal c2257M c2257S 2) c2257t.values = true := by
  decide +kernel
noncomputable def c2257 : VerifiedNonhalting4 := ⟨c2257M,
  GhostNGram.check_neverHalts c2257M c2257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2257t_closed)⟩
noncomputable def c2258M : Machine 4 := unpackMachine4 20489213397
noncomputable def c2258tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ccc300c730cccc03030cc0f3300cf00f3c030f0000c33030cc3c33cf0
noncomputable def c2258tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f30cfc3cce0c03830ce300fc03fd30ff4c33d00fc4c03d303f73032
noncomputable def c2258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2258tl c2258tr
noncomputable def c2258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2258t⟩
theorem c2258tl_closed : every (GhostNGram.checkLocal c2258M c2258S 2) c2258tl.values = true := by
  decide +kernel
theorem c2258tr_closed : every (GhostNGram.checkLocal c2258M c2258S 2) c2258tr.values = true := by
  decide +kernel
theorem c2258t_closed : every (GhostNGram.checkLocal c2258M c2258S 2) c2258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2258tl c2258tr (by decide +kernel) c2258tl_closed c2258tr_closed
noncomputable def c2258 : VerifiedNonhalting4 := ⟨c2258M,
  GhostNGram.check_neverHalts c2258M c2258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2258t_closed)⟩
noncomputable def c2259M : Machine 4 := unpackMachine4 7689213597
noncomputable def c2259tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f1033c7333c300c400f1cccc3303c000c003300ccc0333c
noncomputable def c2259tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333c330eccc38c0cfcc0c8300e303f40cfd333f7300e
noncomputable def c2259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2259tl c2259tr
noncomputable def c2259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2259t⟩
theorem c2259tl_closed : every (GhostNGram.checkLocal c2259M c2259S 2) c2259tl.values = true := by
  decide +kernel
theorem c2259tr_closed : every (GhostNGram.checkLocal c2259M c2259S 2) c2259tr.values = true := by
  decide +kernel
theorem c2259t_closed : every (GhostNGram.checkLocal c2259M c2259S 2) c2259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2259tl c2259tr (by decide +kernel) c2259tl_closed c2259tr_closed
noncomputable def c2259 : VerifiedNonhalting4 := ⟨c2259M,
  GhostNGram.check_neverHalts c2259M c2259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2259t_closed)⟩
noncomputable def c2260M : Machine 4 := unpackMachine4 20489213597
noncomputable def c2260tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c400f1ccff03ffccfff3303ccc3f00ff0000c033f00ffc033fc
noncomputable def c2260tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffccfff0ff38c0ff30fff30320c0380ffd303f4c3fd33ff433ce
noncomputable def c2260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2260tl c2260tr
noncomputable def c2260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2260t⟩
theorem c2260tl_closed : every (GhostNGram.checkLocal c2260M c2260S 2) c2260tl.values = true := by
  decide +kernel
theorem c2260tr_closed : every (GhostNGram.checkLocal c2260M c2260S 2) c2260tr.values = true := by
  decide +kernel
theorem c2260t_closed : every (GhostNGram.checkLocal c2260M c2260S 2) c2260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2260tl c2260tr (by decide +kernel) c2260tl_closed c2260tr_closed
noncomputable def c2260 : VerifiedNonhalting4 := ⟨c2260M,
  GhostNGram.check_neverHalts c2260M c2260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2260t_closed)⟩
noncomputable def c2261M : Machine 4 := unpackMachine4 20489237337
noncomputable def c2261tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f1033c4cccc300c400f1cccc0c0cc000c003300ccc00ccc
noncomputable def c2261tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333fcccfc330eccc3b303fcc0c8300e303f40cfd333f7300e
noncomputable def c2261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2261tl c2261tr
noncomputable def c2261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2261t⟩
theorem c2261tl_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tl.values = true := by
  decide +kernel
theorem c2261tr_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tr.values = true := by
  decide +kernel
theorem c2261t_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2261tl c2261tr (by decide +kernel) c2261tl_closed c2261tr_closed
noncomputable def c2261 : VerifiedNonhalting4 := ⟨c2261M,
  GhostNGram.check_neverHalts c2261M c2261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2261t_closed)⟩
noncomputable def c2262M : Machine 4 := unpackMachine4 20489237377
noncomputable def c2262tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd033f4c0f1033c4ccf133330c031000c0c0cc0333000f1
noncomputable def c2262tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333fcccfc330eccc3b303fcccc8300ecc0c803320cccb300e
noncomputable def c2262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c2262tl c2262tr
noncomputable def c2262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2262t⟩
theorem c2262tl_closed : every (GhostNGram.checkLocal c2262M c2262S 2) c2262tl.values = true := by
  decide +kernel
theorem c2262tr_closed : every (GhostNGram.checkLocal c2262M c2262S 2) c2262tr.values = true := by
  decide +kernel
theorem c2262t_closed : every (GhostNGram.checkLocal c2262M c2262S 2) c2262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c2262tl c2262tr (by decide +kernel) c2262tl_closed c2262tr_closed
noncomputable def c2262 : VerifiedNonhalting4 := ⟨c2262M,
  GhostNGram.check_neverHalts c2262M c2262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2262t_closed)⟩
noncomputable def c2263M : Machine 4 := unpackMachine4 20489237537
noncomputable def c2263tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4c0fd33ff0c031003c4c0fc30ff00ff0000c033f00ffc00ffc
noncomputable def c2263tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffff3fffcc3fc33ffccffc33ce0ff3b303203ff4cffd0c03b303f
noncomputable def c2263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2263tl c2263tr
noncomputable def c2263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2263t⟩
theorem c2263tl_closed : every (GhostNGram.checkLocal c2263M c2263S 2) c2263tl.values = true := by
  decide +kernel
theorem c2263tr_closed : every (GhostNGram.checkLocal c2263M c2263S 2) c2263tr.values = true := by
  decide +kernel
theorem c2263t_closed : every (GhostNGram.checkLocal c2263M c2263S 2) c2263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2263tl c2263tr (by decide +kernel) c2263tl_closed c2263tr_closed
noncomputable def c2263 : VerifiedNonhalting4 := ⟨c2263M,
  GhostNGram.check_neverHalts c2263M c2263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2263t_closed)⟩
noncomputable def c2264M : Machine 4 := unpackMachine4 20489237577
noncomputable def c2264tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff4cffd03fc4c0fd30ff4cffc300c4c3fc000c0c0fc03ff000f1
noncomputable def c2264tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffff3fffcc3fc33ffccffc33ce0ff383ff20cfc80ff20c03b303f
noncomputable def c2264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2264tl c2264tr
noncomputable def c2264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2264t⟩
theorem c2264tl_closed : every (GhostNGram.checkLocal c2264M c2264S 2) c2264tl.values = true := by
  decide +kernel
theorem c2264tr_closed : every (GhostNGram.checkLocal c2264M c2264S 2) c2264tr.values = true := by
  decide +kernel
theorem c2264t_closed : every (GhostNGram.checkLocal c2264M c2264S 2) c2264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2264tl c2264tr (by decide +kernel) c2264tl_closed c2264tr_closed
noncomputable def c2264 : VerifiedNonhalting4 := ⟨c2264M,
  GhostNGram.check_neverHalts c2264M c2264S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2264t_closed)⟩
noncomputable def c2265M : Machine 4 := unpackMachine4 9253217
noncomputable def c2265t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fce0c03833ce33ff4c3fd03ff7303203fc4c031003c40ff0000c033f00ffc0c0fd
noncomputable def c2265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2265t⟩
theorem c2265t_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265t.values = true := by
  decide +kernel
noncomputable def c2265 : VerifiedNonhalting4 := ⟨c2265M,
  GhostNGram.check_neverHalts c2265M c2265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2265t_closed)⟩
noncomputable def c2266M : Machine 4 := unpackMachine4 73277237
noncomputable def c2266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3303b0fd30c83c3c3c703103c40cc00c000cc3300fd
noncomputable def c2266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2266t⟩
theorem c2266t_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266t.values = true := by
  decide +kernel
noncomputable def c2266 : VerifiedNonhalting4 := ⟨c2266M,
  GhostNGram.check_neverHalts c2266M c2266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2266t_closed)⟩
noncomputable def c2267M : Machine 4 := unpackMachine4 73277257
noncomputable def c2267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc0c40f1c3c70cc00c000c0330031
noncomputable def c2267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0c3c3f4c32303b0c3
noncomputable def c2267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2267tl c2267tr
noncomputable def c2267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2267t⟩
theorem c2267tl_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267tl.values = true := by
  decide +kernel
theorem c2267tr_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267tr.values = true := by
  decide +kernel
theorem c2267t_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2267tl c2267tr (by decide +kernel) c2267tl_closed c2267tr_closed
noncomputable def c2267 : VerifiedNonhalting4 := ⟨c2267M,
  GhostNGram.check_neverHalts c2267M c2267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2267t_closed)⟩
noncomputable def c2268M : Machine 4 := unpackMachine4 73277277
noncomputable def c2268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3003b0fd30c8c0ec3c703103c70cc00c00cc00c40fd
noncomputable def c2268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2268t⟩
theorem c2268t_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268t.values = true := by
  decide +kernel
noncomputable def c2268 : VerifiedNonhalting4 := ⟨c2268M,
  GhostNGram.check_neverHalts c2268M c2268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2268t_closed)⟩
noncomputable def c2269M : Machine 4 := unpackMachine4 73277337
noncomputable def c2269tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c40cf133330c031003c400cc303303330000c00330cccc00ccc
noncomputable def c2269tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c3ccf0c330eccc3803c3cc0c8300e303f40cfd333f7300e
noncomputable def c2269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2269tl c2269tr
noncomputable def c2269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2269t⟩
theorem c2269tl_closed : every (GhostNGram.checkLocal c2269M c2269S 2) c2269tl.values = true := by
  decide +kernel
theorem c2269tr_closed : every (GhostNGram.checkLocal c2269M c2269S 2) c2269tr.values = true := by
  decide +kernel
theorem c2269t_closed : every (GhostNGram.checkLocal c2269M c2269S 2) c2269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2269tl c2269tr (by decide +kernel) c2269tl_closed c2269tr_closed
noncomputable def c2269 : VerifiedNonhalting4 := ⟨c2269M,
  GhostNGram.check_neverHalts c2269M c2269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2269t_closed)⟩
noncomputable def c2270M : Machine 4 := unpackMachine4 73277377
noncomputable def c2270tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f40cfd303c40cf1333c4cccc300c4c0cc000c000cc0333000f1
noncomputable def c2270tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c3ccf0c330eccc3803c3cccc8300ecc0c803320cccb300e
noncomputable def c2270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c2270tl c2270tr
noncomputable def c2270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2270t⟩
theorem c2270tl_closed : every (GhostNGram.checkLocal c2270M c2270S 2) c2270tl.values = true := by
  decide +kernel
theorem c2270tr_closed : every (GhostNGram.checkLocal c2270M c2270S 2) c2270tr.values = true := by
  decide +kernel
theorem c2270t_closed : every (GhostNGram.checkLocal c2270M c2270S 2) c2270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c2270tl c2270tr (by decide +kernel) c2270tl_closed c2270tr_closed
noncomputable def c2270 : VerifiedNonhalting4 := ⟨c2270M,
  GhostNGram.check_neverHalts c2270M c2270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2270t_closed)⟩
noncomputable def c2271M : Machine 4 := unpackMachine4 73277397
noncomputable def c2271tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf103330ccc0c70f000c303003c300c
noncomputable def c2271tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f7ff1c0f73f133c7cf10fc4ff1
noncomputable def c2271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2271tll c2271tlr
noncomputable def c2271trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc03f00ccce30c8c0ef03bcce
noncomputable def c2271trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0fcc33c0ff03330c3c3
noncomputable def c2271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c2271trl c2271trr
noncomputable def c2271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2271tl c2271tr
noncomputable def c2271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2271t⟩
theorem c2271tll_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tll.values = true := by
  decide +kernel
theorem c2271tlr_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tlr.values = true := by
  decide +kernel
theorem c2271tl_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2271tll c2271tlr (by decide +kernel) c2271tll_closed c2271tlr_closed
theorem c2271trl_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271trl.values = true := by
  decide +kernel
theorem c2271trr_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271trr.values = true := by
  decide +kernel
theorem c2271tr_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c2271trl c2271trr (by decide +kernel) c2271trl_closed c2271trr_closed
theorem c2271t_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2271tl c2271tr (by decide +kernel) c2271tl_closed c2271tr_closed
noncomputable def c2271 : VerifiedNonhalting4 := ⟨c2271M,
  GhostNGram.check_neverHalts c2271M c2271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2271t_closed)⟩
noncomputable def c2272M : Machine 4 := unpackMachine4 73277477
noncomputable def c2272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0cc0ec3f4c320f0c0f1c3c70fc00c00fcc0c40fd
noncomputable def c2272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2272t⟩
theorem c2272t_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272t.values = true := by
  decide +kernel
noncomputable def c2272 : VerifiedNonhalting4 := ⟨c2272M,
  GhostNGram.check_neverHalts c2272M c2272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2272t_closed)⟩
noncomputable def c2273M : Machine 4 := unpackMachine4 73277537
noncomputable def c2273tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031003c4c3fc03ff0cffc0ffc0c0fc000c033f003fc003fc
noncomputable def c2273tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc30ff0c33ce0ff3833c333ff73032303f4c3fd03ff4300e
noncomputable def c2273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2273tl c2273tr
noncomputable def c2273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2273t⟩
theorem c2273tl_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273tl.values = true := by
  decide +kernel
theorem c2273tr_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273tr.values = true := by
  decide +kernel
theorem c2273t_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2273tl c2273tr (by decide +kernel) c2273tl_closed c2273tr_closed
noncomputable def c2273 : VerifiedNonhalting4 := ⟨c2273M,
  GhostNGram.check_neverHalts c2273M c2273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2273t_closed)⟩
noncomputable def c2274M : Machine 4 := unpackMachine4 73277557
noncomputable def c2274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f133c7cf1cfc703103c40fc00c303cc3f30f1
noncomputable def c2274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0c3c3330fcc3cf0fc0e3338c3203f70fd303bcce
noncomputable def c2274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2274tl c2274tr
noncomputable def c2274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2274t⟩
theorem c2274tl_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274tl.values = true := by
  decide +kernel
theorem c2274tr_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274tr.values = true := by
  decide +kernel
theorem c2274t_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2274tl c2274tr (by decide +kernel) c2274tl_closed c2274tr_closed
noncomputable def c2274 : VerifiedNonhalting4 := ⟨c2274M,
  GhostNGram.check_neverHalts c2274M c2274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2274t_closed)⟩
noncomputable def c2275M : Machine 4 := unpackMachine4 73277577
noncomputable def c2275tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd30ff4c031003c40ff130ff00ffc000c0c0fc00ff0cffc
noncomputable def c2275tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc30ff0c33ce0ff3833c303fc83ff233ff730320cfc8300e
noncomputable def c2275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2275tl c2275tr
noncomputable def c2275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2275t⟩
theorem c2275tl_closed : every (GhostNGram.checkLocal c2275M c2275S 2) c2275tl.values = true := by
  decide +kernel
theorem c2275tr_closed : every (GhostNGram.checkLocal c2275M c2275S 2) c2275tr.values = true := by
  decide +kernel
theorem c2275t_closed : every (GhostNGram.checkLocal c2275M c2275S 2) c2275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2275tl c2275tr (by decide +kernel) c2275tl_closed c2275tr_closed
noncomputable def c2275 : VerifiedNonhalting4 := ⟨c2275M,
  GhostNGram.check_neverHalts c2275M c2275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2275t_closed)⟩
noncomputable def c2276M : Machine 4 := unpackMachine4 73277597
noncomputable def c2276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0cc0ec3f4c320f0c0f1c3c70fc00c00fcc0c40fd
noncomputable def c2276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2276t⟩
theorem c2276t_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276t.values = true := by
  decide +kernel
noncomputable def c2276 : VerifiedNonhalting4 := ⟨c2276M,
  GhostNGram.check_neverHalts c2276M c2276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2276t_closed)⟩
noncomputable def c2277M : Machine 4 := unpackMachine4 137277217
noncomputable def c2277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0cc3230383c3c3c40fd00c303103c70fd
noncomputable def c2277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2277t⟩
theorem c2277t_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277t.values = true := by
  decide +kernel
noncomputable def c2277 : VerifiedNonhalting4 := ⟨c2277M,
  GhostNGram.check_neverHalts c2277M c2277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2277t_closed)⟩
noncomputable def c2278M : Machine 4 := unpackMachine4 201277217
noncomputable def c2278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3200f40fdc3f40f100c0031c0c70f1
noncomputable def c2278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0c330380cec33b0c3
noncomputable def c2278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2278tl c2278tr
noncomputable def c2278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2278t⟩
theorem c2278tl_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tl.values = true := by
  decide +kernel
theorem c2278tr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tr.values = true := by
  decide +kernel
theorem c2278t_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2278tl c2278tr (by decide +kernel) c2278tl_closed c2278tr_closed
noncomputable def c2278 : VerifiedNonhalting4 := ⟨c2278M,
  GhostNGram.check_neverHalts c2278M c2278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2278t_closed)⟩
noncomputable def c2279M : Machine 4 := unpackMachine4 7945277217
noncomputable def c2279tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f4ccfd033c4ccf1303f4c031003c43330000c00330cccc0c0f1
noncomputable def c2279tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333f33c30033cc0cfccc3803c30c03b300e0cc3833c3
noncomputable def c2279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2279tl c2279tr
noncomputable def c2279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2279t⟩
theorem c2279tl_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279tl.values = true := by
  decide +kernel
theorem c2279tr_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279tr.values = true := by
  decide +kernel
theorem c2279t_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2279tl c2279tr (by decide +kernel) c2279tl_closed c2279tr_closed
noncomputable def c2279 : VerifiedNonhalting4 := ⟨c2279M,
  GhostNGram.check_neverHalts c2279M c2279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2279t_closed)⟩
noncomputable def c2280M : Machine 4 := unpackMachine4 20745277217
noncomputable def c2280tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffd33ff40ff1303f4c3fd0ffc0c031000c033f003fc000f1
noncomputable def c2280tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff33ffcc0ff00ffcc3ff0cf0c0fc30c03833ce0ff383fc3
noncomputable def c2280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2280tl c2280tr
noncomputable def c2280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2280t⟩
theorem c2280tl_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tl.values = true := by
  decide +kernel
theorem c2280tr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tr.values = true := by
  decide +kernel
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2280tl c2280tr (by decide +kernel) c2280tl_closed c2280tr_closed
noncomputable def c2280 : VerifiedNonhalting4 := ⟨c2280M,
  GhostNGram.check_neverHalts c2280M c2280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2280t_closed)⟩
noncomputable def c2281M : Machine 4 := unpackMachine4 393277237
noncomputable def c2281t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ce0cf0cc0fdcc0c8300e300c400f1000c003f003c300ff1
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2281t⟩
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 2) c2281t.values = true := by
  decide +kernel
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 393277257
noncomputable def c2282t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c30cf0c300e303f730320c33800f100fc40f0c000c0030c300c4c03d
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2282t⟩
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 2) c2282t.values = true := by
  decide +kernel
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 393277277
noncomputable def c2283t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ce0cf0f303200fc8300e003c40ff1000c00f0c300c4c0fd
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2283t⟩
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 2) c2283t.values = true := by
  decide +kernel
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 393277297
noncomputable def c2284tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15009d9990b5402766642d5077d9992b54027a5b0015077d9992b541df6664015009e96c0b541dfa5b0ad5077e96c00001dfa5b0000000006000001df6614015077e96c0b54027a5b0
noncomputable def c2284tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16b3d2ea84b5acf4baa1ad6afd2ea8405abf4baa12d6afd2ea84002cf4baa14660000267405400077954660001de54000000328101500000a0519800002810000fd2ca04002bf4baa1
noncomputable def c2284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2977488660068) c2284tll c2284tlr
noncomputable def c2284trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16a09e90b8b5a827a42e2d6a77e90b80029dfa42e016a77e90bab5a9dfa42ecc0a0000e0ab540013ce92a0a0000e0ab5400efce9015003bf3a4b5400efce92d50004f3a4002800040e
noncomputable def c2284trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa860013d5baa18004f56ca8600efd5baa32004ed0c00600efd5baa1803bf56ca8c80efb43aa3203bed0ea8c800084e2a32001e0faa8c800783e000a03bec8ca8c8013b43
noncomputable def c2284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979233506350) c2284trl c2284trr
noncomputable def c2284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979314055841) c2284tl c2284tr
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x13d1dfa002603bc0038000), (unpackWindows 11 3 5 0x15464a8cd6b52d6a02d519856a82d5002a00028000), c2284t⟩
theorem c2284tll_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284tll.values = true := by
  decide +kernel
theorem c2284tlr_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284tlr.values = true := by
  decide +kernel
theorem c2284tl_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2977488660068) c2284tll c2284tlr (by decide +kernel) c2284tll_closed c2284tlr_closed
theorem c2284trl_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284trl.values = true := by
  decide +kernel
theorem c2284trr_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284trr.values = true := by
  decide +kernel
theorem c2284tr_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979233506350) c2284trl c2284trr (by decide +kernel) c2284trl_closed c2284trr_closed
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979314055841) c2284tl c2284tr (by decide +kernel) c2284tl_closed c2284tr_closed
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 393277337
noncomputable def c2285tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccfd33cc400f1303f4c031000c00c3003c30cc31
noncomputable def c2285tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc30c0383c0e0cf0f33f2cc0cb3c32cfccb3ff2
noncomputable def c2285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2285tl c2285tr
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2285t⟩
theorem c2285tl_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285tl.values = true := by
  decide +kernel
theorem c2285tr_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285tr.values = true := by
  decide +kernel
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2285tl c2285tr (by decide +kernel) c2285tl_closed c2285tr_closed
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 393277377
noncomputable def c2286tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffd003c4c0fd333f4cc31000c00f0c300c4cf31
noncomputable def c2286tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc30c0383c0e0cf0f33f2030cb3c32cfccb3ff2
noncomputable def c2286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2286tl c2286tr
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2286t⟩
theorem c2286tl_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286tl.values = true := by
  decide +kernel
theorem c2286tr_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286tr.values = true := by
  decide +kernel
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2286tl c2286tr (by decide +kernel) c2286tl_closed c2286tr_closed
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 393277397
noncomputable def c2287tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffd003c4c0fd333f4cc31000c00f0c300c4cf31
noncomputable def c2287tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc30f0380c030cf0f3ff2cf0cb3f32ccfc8300e
noncomputable def c2287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2287tl c2287tr
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2287t⟩
theorem c2287tl_closed : every (GhostNGram.checkLocal c2287M c2287S 2) c2287tl.values = true := by
  decide +kernel
theorem c2287tr_closed : every (GhostNGram.checkLocal c2287M c2287S 2) c2287tr.values = true := by
  decide +kernel
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 2) c2287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2287tl c2287tr (by decide +kernel) c2287tl_closed c2287tr_closed
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 393277437
noncomputable def c2288tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cccfc03ff0cffc330f0000c00f300c3c033f0
noncomputable def c2288tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f4c3f133fc400f103cf0cf3c300c40cf1
noncomputable def c2288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c2288tll c2288tlr
noncomputable def c2288trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc338300e0fc38cffd00ff4c3fd03ff73032
noncomputable def c2288trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff0c0fc30ff0c33c3cff3830c3cc30f33c3
noncomputable def c2288tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c2288trl c2288trr
noncomputable def c2288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2288tl c2288tr
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c2288t⟩
theorem c2288tll_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288tll.values = true := by
  decide +kernel
theorem c2288tlr_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288tlr.values = true := by
  decide +kernel
theorem c2288tl_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c2288tll c2288tlr (by decide +kernel) c2288tll_closed c2288tlr_closed
theorem c2288trl_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288trl.values = true := by
  decide +kernel
theorem c2288trr_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288trr.values = true := by
  decide +kernel
theorem c2288tr_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c2288trl c2288trr (by decide +kernel) c2288trl_closed c2288trr_closed
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2288tl c2288tr (by decide +kernel) c2288tl_closed c2288tr_closed
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 393277457
noncomputable def c2289tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3c433f1003c4c031f00c4f0f13fcf00f3c0fcf0f33c000c0333cfccf3ff3c
noncomputable def c2289tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf0ff3c3fc30ff0ce3c30c33c3fc03b30320c038c0fdfcfc7c03df03f4f0ce
noncomputable def c2289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c2289tl c2289tr
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c2289t⟩
theorem c2289tl_closed : every (GhostNGram.checkLocal c2289M c2289S 2) c2289tl.values = true := by
  decide +kernel
theorem c2289tr_closed : every (GhostNGram.checkLocal c2289M c2289S 2) c2289tr.values = true := by
  decide +kernel
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 2) c2289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c2289tl c2289tr (by decide +kernel) c2289tl_closed c2289tr_closed
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 393277477
noncomputable def c2290tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf133cf0c031003c4c33c000c00f3000cf00f3c
noncomputable def c2290tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c80ffd33ff403fd33fc4c03d303f4c3fd
noncomputable def c2290tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c2290tll c2290tlr
noncomputable def c2290trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc338300e0fc383ff2cc3c833f2ccfcb3ff2
noncomputable def c2290trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff0c0fc30ff0c33c3cff3830c3cc30f33c3
noncomputable def c2290tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c2290trl c2290trr
noncomputable def c2290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2290tl c2290tr
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c2290t⟩
theorem c2290tll_closed : every (GhostNGram.checkLocal c2290M c2290S 2) c2290tll.values = true := by
  decide +kernel
theorem c2290tlr_closed : every (GhostNGram.checkLocal c2290M c2290S 2) c2290tlr.values = true := by
  decide +kernel
theorem c2290tl_closed : every (GhostNGram.checkLocal c2290M c2290S 2) c2290tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c2290tll c2290tlr (by decide +kernel) c2290tll_closed c2290tlr_closed
theorem c2290trl_closed : every (GhostNGram.checkLocal c2290M c2290S 2) c2290trl.values = true := by
  decide +kernel
theorem c2290trr_closed : every (GhostNGram.checkLocal c2290M c2290S 2) c2290trr.values = true := by
  decide +kernel
theorem c2290tr_closed : every (GhostNGram.checkLocal c2290M c2290S 2) c2290tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c2290trl c2290trr (by decide +kernel) c2290trl_closed c2290trr_closed
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 2) c2290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2290tl c2290tr (by decide +kernel) c2290tl_closed c2290tr_closed
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
noncomputable def c2291M : Machine 4 := unpackMachine4 393277497
noncomputable def c2291t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0f30320c03800f1000c00f3c300c4c0fd
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2291t⟩
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291t.values = true := by
  decide +kernel
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
noncomputable def c2292M : Machine 4 := unpackMachine4 393277537
noncomputable def c2292tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33d003c403f1300f40f3c000c00cf000cf0c031
noncomputable def c2292tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0c30c30f30c30ce303f730320c0383cce
noncomputable def c2292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c2292tl c2292tr
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c2292t⟩
theorem c2292tl_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tl.values = true := by
  decide +kernel
theorem c2292tr_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tr.values = true := by
  decide +kernel
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c2292tl c2292tr (by decide +kernel) c2292tl_closed c2292tr_closed
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 393277557
noncomputable def c2293tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x159800002810000000ca04b5502766e4ad5409d9b9005400002812d5477d9b92b551df66e4000000006000001df6694015477d9b9005502766e4
noncomputable def c2293tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb5acecdaa9ad6b3b36aa6b5abecdaa9000b3b36aa405acecdaa9000afb36aa405abecdaa90150001de55598000779556600002674b5abecdaa9
noncomputable def c2293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65852033) c2293tll c2293tlr
noncomputable def c2293trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb5a9df6536ad6a77d94d8002800040e000a77d94d805a9df6536ad54004f364a8280003822d5403bf366b5500efcd92d54004f3673028000382
noncomputable def c2293trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaab2004ed0caac80efb43aab203bed0caac8013b43aab2001e0faaac800084e2d6a09d94dab5a82765362ab2001e0f800280efb23
noncomputable def c2293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24295990582) c2293trl c2293trr
noncomputable def c2293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817995993) c2293tl c2293tr
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x13b1df6002603bc0038000), (unpackWindows 12 3 5 0xaab25566b5a96b5016aacc2b5516aa015402a00028000), c2293t⟩
theorem c2293tll_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tll.values = true := by
  decide +kernel
theorem c2293tlr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tlr.values = true := by
  decide +kernel
theorem c2293tl_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65852033) c2293tll c2293tlr (by decide +kernel) c2293tll_closed c2293tlr_closed
theorem c2293trl_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trl.values = true := by
  decide +kernel
theorem c2293trr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trr.values = true := by
  decide +kernel
theorem c2293tr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24295990582) c2293trl c2293trr (by decide +kernel) c2293trl_closed c2293trr_closed
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817995993) c2293tl c2293tr (by decide +kernel) c2293tl_closed c2293tr_closed
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 393277577
noncomputable def c2294tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3d00fc4c03d30cf4c031000c0033c03cf000f1
noncomputable def c2294tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0c30c30f30c30cecc0c80cf20c0383cce
noncomputable def c2294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2294tl c2294tr
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c2294t⟩
theorem c2294tl_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294tl.values = true := by
  decide +kernel
theorem c2294tr_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294tr.values = true := by
  decide +kernel
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2294tl c2294tr (by decide +kernel) c2294tl_closed c2294tr_closed
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 393277597
noncomputable def c2295tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303f4c33d33cf4c3f1033c4ccf1300f400f133cf0c03130cf0003000cc0033c03cf0c0f1
noncomputable def c2295tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333c3cf30c33c30330c30c3cc30c3cc3cc3383f0ecfc38330e0c03b300eccc3b3cce
noncomputable def c2295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2295tl c2295tr
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2295t⟩
theorem c2295tl_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295tl.values = true := by
  decide +kernel
theorem c2295tr_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295tr.values = true := by
  decide +kernel
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2295tl c2295tr (by decide +kernel) c2295tl_closed c2295tr_closed
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 457277217
noncomputable def c2296tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffd03cf4c0fd00ff40f31000c0c03100cc400f1
noncomputable def c2296tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c0cc30cf0c3ff20c3c83cf20cfc8300e
noncomputable def c2296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2296tl c2296tr
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2296t⟩
theorem c2296tl_closed : every (GhostNGram.checkLocal c2296M c2296S 2) c2296tl.values = true := by
  decide +kernel
theorem c2296tr_closed : every (GhostNGram.checkLocal c2296M c2296S 2) c2296tr.values = true := by
  decide +kernel
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 2) c2296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2296tl c2296tr (by decide +kernel) c2296tl_closed c2296tr_closed
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 521277217
noncomputable def c2297t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c30cf0c0f0e0c038030e0c338c03d303f400f1000c0c03100fc73032
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2297t⟩
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 2) c2297t.values = true := by
  decide +kernel
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 1865277217
noncomputable def c2298tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1ccc40f1c3c43f000c033003c3031
noncomputable def c2298tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2cff4c323ccb0fdc0f733d03f43fd
noncomputable def c2298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2298tll c2298tlr
noncomputable def c2298trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303c00cc030c0cfce3038f0e3338003
noncomputable def c2298trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f00f0c3cfc3330c3c3cf0c00f
noncomputable def c2298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c2298trl c2298trr
noncomputable def c2298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2298tl c2298tr
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2298t⟩
theorem c2298tll_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298tll.values = true := by
  decide +kernel
theorem c2298tlr_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298tlr.values = true := by
  decide +kernel
theorem c2298tl_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2298tll c2298tlr (by decide +kernel) c2298tll_closed c2298tlr_closed
theorem c2298trl_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298trl.values = true := by
  decide +kernel
theorem c2298trr_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298trr.values = true := by
  decide +kernel
theorem c2298tr_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c2298trl c2298trr (by decide +kernel) c2298trl_closed c2298trr_closed
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2298tl c2298tr (by decide +kernel) c2298tl_closed c2298tr_closed
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 8265277217
noncomputable def c2299tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffd003c4c0fd333f4cc31000c00c30300c4cf31
noncomputable def c2299tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f0f03833c30ff0f3ff2cf0cb3f32ccfc8300e
noncomputable def c2299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2299tl c2299tr
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2299t⟩
theorem c2299tl_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tl.values = true := by
  decide +kernel
theorem c2299tr_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tr.values = true := by
  decide +kernel
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2299tl c2299tr (by decide +kernel) c2299tl_closed c2299tr_closed
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 14665277217
noncomputable def c2300tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1c0c733103c4cf000c0c303cc0ff0
noncomputable def c2300tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2cff4c323ccb0fdc0f733d03f43fd
noncomputable def c2300tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2300tll c2300tlr
noncomputable def c2300trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303c00cc030c0cfce3038f0e3338003
noncomputable def c2300trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccff03f0cfcfc3330c3c3cf0c03f
noncomputable def c2300tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c2300trl c2300trr
noncomputable def c2300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2300tl c2300tr
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2300t⟩
theorem c2300tll_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300tll.values = true := by
  decide +kernel
theorem c2300tlr_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300tlr.values = true := by
  decide +kernel
theorem c2300tl_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2300tll c2300tlr (by decide +kernel) c2300tll_closed c2300tlr_closed
theorem c2300trl_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300trl.values = true := by
  decide +kernel
theorem c2300trr_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300trr.values = true := by
  decide +kernel
theorem c2300tr_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c2300trl c2300trr (by decide +kernel) c2300trl_closed c2300trr_closed
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2300tl c2300tr (by decide +kernel) c2300tl_closed c2300tr_closed
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 21065277217
noncomputable def c2301tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd300f4c33d33cf400f1000c00cf0300c403f1
noncomputable def c2301tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc33c300cfc30c30c03830ce0f3383cc3
noncomputable def c2301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2301tl c2301tr
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c2301t⟩
theorem c2301tl_closed : every (GhostNGram.checkLocal c2301M c2301S 2) c2301tl.values = true := by
  decide +kernel
theorem c2301tr_closed : every (GhostNGram.checkLocal c2301M c2301S 2) c2301tr.values = true := by
  decide +kernel
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 2) c2301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2301tl c2301tr (by decide +kernel) c2301tl_closed c2301tr_closed
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 713277237
noncomputable def c2302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3303b0fd30c83f3c3c703103c4ccc00c300cf3300fd
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2302t⟩
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302t.values = true := by
  decide +kernel
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 713277257
noncomputable def c2303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f1c0f7ccc00c3c0c3333031
noncomputable def c2303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcf330c8c0e33cc3f3
noncomputable def c2303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2303tl c2303tr
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2303t⟩
theorem c2303tl_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303tl.values = true := by
  decide +kernel
theorem c2303tr_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303tr.values = true := by
  decide +kernel
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2303tl c2303tr (by decide +kernel) c2303tl_closed c2303tr_closed
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 713277277
noncomputable def c2304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fccc0e30cb00e0fcc0fd03c70f100c40303333cccc0c70fd
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2304t⟩
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304t.values = true := by
  decide +kernel
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 713277337
noncomputable def c2305tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c4c0fd30cc4c031330c4cf313cf30f0cc3f330330c000c00c0c0fc30ffcc
noncomputable def c2305tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc3ff30c03b33f2cffc83c0ecc3cb3332cfccb303230ff4cffdcf0cb3cf2
noncomputable def c2305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c2305tl c2305tr
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2305t⟩
theorem c2305tl_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tl.values = true := by
  decide +kernel
theorem c2305tr_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tr.values = true := by
  decide +kernel
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c2305tl c2305tr (by decide +kernel) c2305tl_closed c2305tr_closed
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 713277377
noncomputable def c2306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcf30e303830e3c3b0fdc3c40fdc0c40303333ccc03c4c32
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2306t⟩
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306t.values = true := by
  decide +kernel
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 713277477
noncomputable def c2307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f038c3230383f303f40f1c3c7cfc00c0cfcc0c70fd
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2307t⟩
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307t.values = true := by
  decide +kernel
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 713277537
noncomputable def c2308tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c43ffc3fff0c0310cff0f3fc000c00ff03c3f00ffc
noncomputable def c2308tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff30cf383fce0cfcf3032303f4c3fd33ff4300e
noncomputable def c2308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2308tl c2308tr
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2308t⟩
theorem c2308tl_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tl.values = true := by
  decide +kernel
theorem c2308tr_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tr.values = true := by
  decide +kernel
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2308tl c2308tr (by decide +kernel) c2308tl_closed c2308tr_closed
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 713277577
noncomputable def c2309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcf3ce30383ce3f3b0fdc3c40fdc0c403033f3cfc03c4c32
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2309t⟩
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309t.values = true := by
  decide +kernel
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 841277217
noncomputable def c2310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e03f70fd30cb0f100c303103c703d
noncomputable def c2310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcf3333bcce33cc3f3
noncomputable def c2310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2310tl c2310tr
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2310t⟩
theorem c2310tl_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tl.values = true := by
  decide +kernel
theorem c2310tr_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tr.values = true := by
  decide +kernel
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2310tl c2310tr (by decide +kernel) c2310tl_closed c2310tr_closed
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
noncomputable def c2311M : Machine 4 := unpackMachine4 1033277237
noncomputable def c2311t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e0cfcc00f1303f7303200f300fcc000c0000c00330c031
noncomputable def c2311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2311t⟩
theorem c2311t_closed : every (GhostNGram.checkLocal c2311M c2311S 2) c2311t.values = true := by
  decide +kernel
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
noncomputable def c2312M : Machine 4 := unpackMachine4 1033277257
noncomputable def c2312tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fd03fc4c0fd00ff4c031000c00ff003f3000f1
noncomputable def c2312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc33f303fcc33ce33ff730320c0383fce
noncomputable def c2312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2312tl c2312tr
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2312t⟩
theorem c2312tl_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312tl.values = true := by
  decide +kernel
theorem c2312tr_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312tr.values = true := by
  decide +kernel
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2312tl c2312tr (by decide +kernel) c2312tl_closed c2312tr_closed
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
noncomputable def c2313M : Machine 4 := unpackMachine4 1033277277
noncomputable def c2313tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fd03ff400fd303f403fd300c400f1000c00ff003f300ff1
noncomputable def c2313tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc03f30cfcc0ff30cf380fcecc0c8300e00f383fce
noncomputable def c2313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2313tl c2313tr
noncomputable def c2313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2313t⟩
theorem c2313tl_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313tl.values = true := by
  decide +kernel
theorem c2313tr_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313tr.values = true := by
  decide +kernel
theorem c2313t_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2313tl c2313tr (by decide +kernel) c2313tl_closed c2313tr_closed
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
noncomputable def c2314M : Machine 4 := unpackMachine4 1033277337
noncomputable def c2314tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c4c3cc03f30cfcccfcc00ff0000c00f300fcc003cc
noncomputable def c2314tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccfd33cf4c0fd033f4cff1033c4c3f103fc4c03d
noncomputable def c2314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2314tll c2314tlr
noncomputable def c2314trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcecf33833ceccf383f0e33ff730320c03b30ce
noncomputable def c2314trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff30cfcf33f30ffcf3cf30c3cf30f30f3cc03f3
noncomputable def c2314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c2314trl c2314trr
noncomputable def c2314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2314tl c2314tr
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c2314t⟩
theorem c2314tll_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tll.values = true := by
  decide +kernel
theorem c2314tlr_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tlr.values = true := by
  decide +kernel
theorem c2314tl_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2314tll c2314tlr (by decide +kernel) c2314tll_closed c2314tlr_closed
theorem c2314trl_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314trl.values = true := by
  decide +kernel
theorem c2314trr_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314trr.values = true := by
  decide +kernel
theorem c2314tr_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c2314trl c2314trr (by decide +kernel) c2314trl_closed c2314trr_closed
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2314tl c2314tr (by decide +kernel) c2314tl_closed c2314tr_closed
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
noncomputable def c2315M : Machine 4 := unpackMachine4 1033277357
noncomputable def c2315tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff40ff1303f4c3fd300c40f31000c00ff003f3000f1
noncomputable def c2315tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff30ff3833f303fcc300ecc0c833f20ffc833ce
noncomputable def c2315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2315tl c2315tr
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2315t⟩
theorem c2315tl_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tl.values = true := by
  decide +kernel
theorem c2315tr_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tr.values = true := by
  decide +kernel
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2315tl c2315tr (by decide +kernel) c2315tl_closed c2315tr_closed
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 1033277377
noncomputable def c2316tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fc4c031003c40cf130f300fcc000c00ff000f30cfcc
noncomputable def c2316tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33032333f4c3fd33ff4c0fd33fc4c03d33cf40cfd
noncomputable def c2316tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2316tll c2316tlr
noncomputable def c2316trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcecf33833ceccf383f0e0fccb3f320c03b30ce
noncomputable def c2316trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff30cfcf33f30ffcf3cf30c3cf30f30f3cc03f3
noncomputable def c2316tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c2316trl c2316trr
noncomputable def c2316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c2316tl c2316tr
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c2316t⟩
theorem c2316tll_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tll.values = true := by
  decide +kernel
theorem c2316tlr_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tlr.values = true := by
  decide +kernel
theorem c2316tl_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2316tll c2316tlr (by decide +kernel) c2316tll_closed c2316tlr_closed
theorem c2316trl_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316trl.values = true := by
  decide +kernel
theorem c2316trr_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316trr.values = true := by
  decide +kernel
theorem c2316tr_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c2316trl c2316trr (by decide +kernel) c2316trl_closed c2316trr_closed
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c2316tl c2316tr (by decide +kernel) c2316tl_closed c2316tr_closed
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 1033277397
noncomputable def c2317tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3d003c403f1300f40fcc000c00cf000f30c031
noncomputable def c2317tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcc30f30f3cc3ccecc0c8300e0c3380f33
noncomputable def c2317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2317tl c2317tr
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2317t⟩
theorem c2317tl_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tl.values = true := by
  decide +kernel
theorem c2317tr_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tr.values = true := by
  decide +kernel
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2317tl c2317tr (by decide +kernel) c2317tl_closed c2317tr_closed
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 1033277477
noncomputable def c2318t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f3cc0c8300e0cf3800f1000c00ffc300c4c0fd
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2318t⟩
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318t.values = true := by
  decide +kernel
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 1033277537
noncomputable def c2319t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff30ff3833f30c038cffdcc0c833ce303f400f103fc40ffc000c00ff0300c4c3fd
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2319t⟩
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319t.values = true := by
  decide +kernel
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 1033277557
noncomputable def c2320t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc3ff30cf3b30320c0383fce30ff40ff1303f4c031000c00ffc003c4cffd
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2320t⟩
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320t.values = true := by
  decide +kernel
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 1033277577
noncomputable def c2321t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff30ff3833f30c03b303203fc833ce30ff40ff1303f4c031000c00ffc003c4cffd
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2321t⟩
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321t.values = true := by
  decide +kernel
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 1033277597
noncomputable def c2322t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcc33f303fcc33cecc0c8300e0ff38c3fd03fc4c0fd300c4003003fc00ffc003c4cffd
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2322t⟩
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 2) c2322t.values = true := by
  decide +kernel
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 1097277217
noncomputable def c2323t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff30cfcc0ff30cf3b30320c0383fce03ff4c0fd30ff400f1000c0c03103fc4cffd
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2323t⟩
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323t.values = true := by
  decide +kernel
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 1161277217
noncomputable def c2324tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffd00ff4c3fd03ff40ff1000c0c031003c4c0fd
noncomputable def c2324tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc33f303fcc0fce03fc8300e0cf383fce
noncomputable def c2324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2324tl c2324tr
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2324t⟩
theorem c2324tl_closed : every (GhostNGram.checkLocal c2324M c2324S 2) c2324tl.values = true := by
  decide +kernel
theorem c2324tr_closed : every (GhostNGram.checkLocal c2324M c2324S 2) c2324tr.values = true := by
  decide +kernel
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 2) c2324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2324tl c2324tr (by decide +kernel) c2324tl_closed c2324tr_closed
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 8905277217
noncomputable def c2325tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff1003c40cf130fc73f30000c00f300fcc0c031
noncomputable def c2325tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc038cffdcc0c8ccfd33cf4c0fd033f4c3fd
noncomputable def c2325tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c2325tll c2325tlr
noncomputable def c2325trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cc3cc3cf3cf3cf3fcecc33b3cceccf3830f3
noncomputable def c2325trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3cc3cf03f3f3ff3ccfcc0ff30ffcc03cf
noncomputable def c2325tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c2325trl c2325trr
noncomputable def c2325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c2325tl c2325tr
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c2325t⟩
theorem c2325tll_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325tll.values = true := by
  decide +kernel
theorem c2325tlr_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325tlr.values = true := by
  decide +kernel
theorem c2325tl_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c2325tll c2325tlr (by decide +kernel) c2325tll_closed c2325tlr_closed
theorem c2325trl_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325trl.values = true := by
  decide +kernel
theorem c2325trr_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325trr.values = true := by
  decide +kernel
theorem c2325tr_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c2325trl c2325trr (by decide +kernel) c2325trl_closed c2325trr_closed
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c2325tl c2325tr (by decide +kernel) c2325tl_closed c2325tr_closed
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 21705277217
noncomputable def c2326t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff0cfcc3ff30cf3b30320c0383fce30ff40ff1303f4c031000c00ff0003c4cffd
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2326t⟩
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326t.values = true := by
  decide +kernel
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 393317217
noncomputable def c2327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc338003f038c3230380cef3c70f133c703100c303003c400d
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2327t⟩
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327t.values = true := by
  decide +kernel
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 8265317217
noncomputable def c2328tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d28e50e0154001d858aa280003822a988852574aa6621495d000a000143800051c32812a980002474055000028100000000600000528e1800000000ca040554294db9
noncomputable def c2328tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x14c90110c5353250c4314caa6221884b01550c428ccaa6000884b2a99886212c002a214a2b000b88528ad4c900004032ab78852f48055429766e00010a51c5c0550110a33
noncomputable def c2328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733804055506) c2328tl c2328tr
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x310c22188529885110a431002214a380040000), (unpackWindows 4 3 5 0x2a9802a80028000), c2328t⟩
theorem c2328tl_closed : every (GhostNGram.checkLocal c2328M c2328S 2) c2328tl.values = true := by
  decide +kernel
theorem c2328tr_closed : every (GhostNGram.checkLocal c2328M c2328S 2) c2328tr.values = true := by
  decide +kernel
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 2) c2328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733804055506) c2328tl c2328tr (by decide +kernel) c2328tl_closed c2328tr_closed
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
noncomputable def c2329M : Machine 4 := unpackMachine4 21065317217
noncomputable def c2329tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x550007616000b0a3d438002d28f50e2a8a0000e080555a14c3d01550a530f4002800050e2a98000247400000032810001478ca04000528f18000000000600000428f18001540000a040552214c3d
noncomputable def c2329tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5542968630154885a18c0555a168632ab08852d4caac42d0b532ab14b42d4caac5a14b532a98002212c002a214a2b015404428cc002c2d0a2b00016851e5c0004294797000b4b428acaac0110b53
noncomputable def c2329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1428345062403) c2329tl c2329tr
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4296b42c885a14a5a1444294b421680110a51f0a3c0040000), (unpackWindows 4 3 5 0x2a9802a80028000), c2329t⟩
theorem c2329tl_closed : every (GhostNGram.checkLocal c2329M c2329S 2) c2329tl.values = true := by
  decide +kernel
theorem c2329tr_closed : every (GhostNGram.checkLocal c2329M c2329S 2) c2329tr.values = true := by
  decide +kernel
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 2) c2329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1428345062403) c2329tl c2329tr (by decide +kernel) c2329tl_closed c2329tr_closed
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 4553317217
noncomputable def c2330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3203c83cd03370cd00c80f1c3c403100c0c30c0c400d
noncomputable def c2330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c0330f3b3ce003cc0e0338ff20fcb3f2003b0ce
noncomputable def c2330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2330tl c2330tr
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2330t⟩
theorem c2330tl_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330tl.values = true := by
  decide +kernel
theorem c2330tr_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330tr.values = true := by
  decide +kernel
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2330tl c2330tr (by decide +kernel) c2330tl_closed c2330tr_closed
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 10953317217
noncomputable def c2331tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3400cdc033403cd003c700f1000c03030300c7000d
noncomputable def c2331tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f2c3cc800f2c03cb0332c00cb303200cc80f32
noncomputable def c2331tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c2331tll c2331tlr
noncomputable def c2331trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc80ff2c3fc8cff2c0fc8c3f2c33c8ccf200fc833f2
noncomputable def c2331trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf0033c0ccf00f3c0033303380fcec3f38000f
noncomputable def c2331tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2331trl c2331trr
noncomputable def c2331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c2331tl c2331tr
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xccc00), c2331t⟩
theorem c2331tll_closed : every (GhostNGram.checkLocal c2331M c2331S 2) c2331tll.values = true := by
  decide +kernel
theorem c2331tlr_closed : every (GhostNGram.checkLocal c2331M c2331S 2) c2331tlr.values = true := by
  decide +kernel
theorem c2331tl_closed : every (GhostNGram.checkLocal c2331M c2331S 2) c2331tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c2331tll c2331tlr (by decide +kernel) c2331tll_closed c2331tlr_closed
theorem c2331trl_closed : every (GhostNGram.checkLocal c2331M c2331S 2) c2331trl.values = true := by
  decide +kernel
theorem c2331trr_closed : every (GhostNGram.checkLocal c2331M c2331S 2) c2331trr.values = true := by
  decide +kernel
theorem c2331tr_closed : every (GhostNGram.checkLocal c2331M c2331S 2) c2331tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2331trl c2331trr (by decide +kernel) c2331trl_closed c2331trr_closed
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 2) c2331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c2331tl c2331tr (by decide +kernel) c2331tl_closed c2331tr_closed
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
noncomputable def c2332M : Machine 4 := unpackMachine4 21193317217
noncomputable def c2332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc70f10fc73f1c3c303100c0c3003c00f1
noncomputable def c2332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300ff0ce333bcce30c8c0ec0340cdc3340ce
noncomputable def c2332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2332tl c2332tr
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2332t⟩
theorem c2332tl_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tl.values = true := by
  decide +kernel
theorem c2332tr_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tr.values = true := by
  decide +kernel
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2332tl c2332tr (by decide +kernel) c2332tl_closed c2332tr_closed
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 23753317217
noncomputable def c2333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c3343cd30cb0f1003703100c0c3003c40cd
noncomputable def c2333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0fff3ce00cc03f033b0cecfc8ff230383ce
noncomputable def c2333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2333tl c2333tr
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2333t⟩
theorem c2333tl_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tl.values = true := by
  decide +kernel
theorem c2333tr_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tr.values = true := by
  decide +kernel
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2333tl c2333tr (by decide +kernel) c2333tl_closed c2333tr_closed
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c2334M : Machine 4 := unpackMachine4 1033317217
noncomputable def c2334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc703100c00f0c3c00f1
noncomputable def c2334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c338ccef338c0e003700d30c80ce
noncomputable def c2334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2334tl c2334tr
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2334t⟩
theorem c2334tl_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tl.values = true := by
  decide +kernel
theorem c2334tr_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tr.values = true := by
  decide +kernel
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2334tl c2334tr (by decide +kernel) c2334tl_closed c2334tr_closed
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 9333217
noncomputable def c2335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcec338c0e0034c32f03b0f133c703100c303003c7cf1
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2335t⟩
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335t.values = true := by
  decide +kernel
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 393357217
noncomputable def c2336tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcdc03370c0d003c7000dc0c34c031330c40c30000c030300f0c0c331
noncomputable def c2336tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc30330f38c0033300c3c0e3033b30f2cf0cb33320c038ccce
noncomputable def c2336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2336tl c2336tr
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c2336t⟩
theorem c2336tl_closed : every (GhostNGram.checkLocal c2336M c2336S 2) c2336tl.values = true := by
  decide +kernel
theorem c2336tr_closed : every (GhostNGram.checkLocal c2336M c2336S 2) c2336tr.values = true := by
  decide +kernel
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 2) c2336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2336tl c2336tr (by decide +kernel) c2336tl_closed c2336tr_closed
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
noncomputable def c2337M : Machine 4 := unpackMachine4 457357217
noncomputable def c2337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0370f10034c3100c0031c0c40f1
noncomputable def c2337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00f0cef0c8c0e0338cce
noncomputable def c2337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2337tl c2337tr
noncomputable def c2337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2337t⟩
theorem c2337tl_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tl.values = true := by
  decide +kernel
theorem c2337tr_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tr.values = true := by
  decide +kernel
theorem c2337t_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2337tl c2337tr (by decide +kernel) c2337tl_closed c2337tr_closed
noncomputable def c2337 : VerifiedNonhalting4 := ⟨c2337M,
  GhostNGram.check_neverHalts c2337M c2337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2337t_closed)⟩
noncomputable def c2338M : Machine 4 := unpackMachine4 8265357217
noncomputable def c2338t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc0ce3000c3003c00373032000c0c031003c4300e
noncomputable def c2338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c2338t⟩
theorem c2338t_closed : every (GhostNGram.checkLocal c2338M c2338S 2) c2338t.values = true := by
  decide +kernel
noncomputable def c2338 : VerifiedNonhalting4 := ⟨c2338M,
  GhostNGram.check_neverHalts c2338M c2338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2338t_closed)⟩
noncomputable def c2339M : Machine 4 := unpackMachine4 21065357217
noncomputable def c2339t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00c003f0c338300e30338c0033003403f1c0034c031000c000f0003c73032
noncomputable def c2339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2339t⟩
theorem c2339t_closed : every (GhostNGram.checkLocal c2339M c2339S 2) c2339t.values = true := by
  decide +kernel
noncomputable def c2339 : VerifiedNonhalting4 := ⟨c2339M,
  GhostNGram.check_neverHalts c2339M c2339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2339t_closed)⟩
noncomputable def c2340M : Machine 4 := unpackMachine4 8393357217
noncomputable def c2340tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc0fcf0ccfc0f3f0cf0c33f30000c33030030c0f0f0
noncomputable def c2340tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccdc30370f0d3033400f1300c4cc3133cc7000d
noncomputable def c2340tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c2340tll c2340tlr
noncomputable def c2340trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03b3f32ccfcb3ff20ff3730320cf370fcd33f373c32
noncomputable def c2340trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f0cccccf330fcccc03330338ccce33f38cc33
noncomputable def c2340tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c2340trl c2340trr
noncomputable def c2340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c2340tl c2340tr
noncomputable def c2340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2340t⟩
theorem c2340tll_closed : every (GhostNGram.checkLocal c2340M c2340S 2) c2340tll.values = true := by
  decide +kernel
theorem c2340tlr_closed : every (GhostNGram.checkLocal c2340M c2340S 2) c2340tlr.values = true := by
  decide +kernel
theorem c2340tl_closed : every (GhostNGram.checkLocal c2340M c2340S 2) c2340tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c2340tll c2340tlr (by decide +kernel) c2340tll_closed c2340tlr_closed
theorem c2340trl_closed : every (GhostNGram.checkLocal c2340M c2340S 2) c2340trl.values = true := by
  decide +kernel
theorem c2340trr_closed : every (GhostNGram.checkLocal c2340M c2340S 2) c2340trr.values = true := by
  decide +kernel
theorem c2340tr_closed : every (GhostNGram.checkLocal c2340M c2340S 2) c2340tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c2340trl c2340trr (by decide +kernel) c2340trl_closed c2340trr_closed
theorem c2340t_closed : every (GhostNGram.checkLocal c2340M c2340S 2) c2340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c2340tl c2340tr (by decide +kernel) c2340tl_closed c2340tr_closed
noncomputable def c2340 : VerifiedNonhalting4 := ⟨c2340M,
  GhostNGram.check_neverHalts c2340M c2340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2340t_closed)⟩
noncomputable def c2341M : Machine 4 := unpackMachine4 21193357217
noncomputable def c2341tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0d30034c30d00fc4c031003c7000d033c0ff303c3c0f030000c330303ccc0fcf0
noncomputable def c2341tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc0f3f0f0ccc0330c0cc33330c338300e3033833cd0c3343ccdcc0c83cce
noncomputable def c2341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2341tl c2341tr
noncomputable def c2341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c2341t⟩
theorem c2341tl_closed : every (GhostNGram.checkLocal c2341M c2341S 2) c2341tl.values = true := by
  decide +kernel
theorem c2341tr_closed : every (GhostNGram.checkLocal c2341M c2341S 2) c2341tr.values = true := by
  decide +kernel
theorem c2341t_closed : every (GhostNGram.checkLocal c2341M c2341S 2) c2341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2341tl c2341tr (by decide +kernel) c2341tl_closed c2341tr_closed
noncomputable def c2341 : VerifiedNonhalting4 := ⟨c2341M,
  GhostNGram.check_neverHalts c2341M c2341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2341t_closed)⟩
noncomputable def c2342M : Machine 4 := unpackMachine4 1033357237
noncomputable def c2342tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c0ccf0cc3c000f00c3c00cf003cc00330c0cc00c30000c30030c30c30f30
noncomputable def c2342tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f0c00333030c33030030c03c30c00c03030000ccf3c003f0c00330c0c
noncomputable def c2342tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c2342tlll c2342tllr
noncomputable def c2342tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f1303c4cf31330c4c331003c70ccc3333330cc3033030cc03330c031
noncomputable def c2342tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c00dc3037000d03fc70ff130034c3f10cfc403f1c33c4ccf1c0fc733f1
noncomputable def c2342tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2342tlrl c2342tlrr
noncomputable def c2342tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196812) c2342tll c2342tlr
noncomputable def c2342trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f34c3cd33334c0cdc333403cdf3c370f0d33c34c30df3037030df0c3700cd
noncomputable def c2342trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3330e0fc3b3c0ecc0383c0e0cc3b3cf2ccfcb3f32cf0cb3332cc3c8300e
noncomputable def c2342trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2342trll c2342trlr
noncomputable def c2342trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0330c0cc33ce3f338c3ce33f38ccce0f33b30ce3033830ce3c33b3cce
noncomputable def c2342trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33cfccf0f33ccccc0f3333cccfc3330ccc3c333c0cccc33cf0cc3333
noncomputable def c2342trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c2342trrl c2342trrr
noncomputable def c2342tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c2342trl c2342trr
noncomputable def c2342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c2342tl c2342tr
noncomputable def c2342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 6 3 2 0x3f30ccc00), c2342t⟩
theorem c2342tlll_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342tlll.values = true := by
  decide +kernel
theorem c2342tllr_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342tllr.values = true := by
  decide +kernel
theorem c2342tll_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c2342tlll c2342tllr (by decide +kernel) c2342tlll_closed c2342tllr_closed
theorem c2342tlrl_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342tlrl.values = true := by
  decide +kernel
theorem c2342tlrr_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342tlrr.values = true := by
  decide +kernel
theorem c2342tlr_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2342tlrl c2342tlrr (by decide +kernel) c2342tlrl_closed c2342tlrr_closed
theorem c2342tl_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196812) c2342tll c2342tlr (by decide +kernel) c2342tll_closed c2342tlr_closed
theorem c2342trll_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342trll.values = true := by
  decide +kernel
theorem c2342trlr_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342trlr.values = true := by
  decide +kernel
theorem c2342trl_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2342trll c2342trlr (by decide +kernel) c2342trll_closed c2342trlr_closed
theorem c2342trrl_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342trrl.values = true := by
  decide +kernel
theorem c2342trrr_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342trrr.values = true := by
  decide +kernel
theorem c2342trr_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c2342trrl c2342trrr (by decide +kernel) c2342trrl_closed c2342trrr_closed
theorem c2342tr_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c2342trl c2342trr (by decide +kernel) c2342trl_closed c2342trr_closed
theorem c2342t_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c2342tl c2342tr (by decide +kernel) c2342tl_closed c2342tr_closed
noncomputable def c2342 : VerifiedNonhalting4 := ⟨c2342M,
  GhostNGram.check_neverHalts c2342M c2342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2342t_closed)⟩
noncomputable def c2343M : Machine 4 := unpackMachine4 1033357257
noncomputable def c2343tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3100330c031330c40cf0000c000f00c3c03cf0
noncomputable def c2343tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0dc3034cc0dc3c34c00d00fc4000dc00340c0d
noncomputable def c2343tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2343tll c2343tlr
noncomputable def c2343trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ce0c0383c0e3033b3f32c0f373032cf0cb33f2
noncomputable def c2343trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf33330cc3c3303cccc0330f338cfce000cc3033
noncomputable def c2343tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c2343trl c2343trr
noncomputable def c2343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c2343tl c2343tr
noncomputable def c2343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c2343t⟩
theorem c2343tll_closed : every (GhostNGram.checkLocal c2343M c2343S 2) c2343tll.values = true := by
  decide +kernel
theorem c2343tlr_closed : every (GhostNGram.checkLocal c2343M c2343S 2) c2343tlr.values = true := by
  decide +kernel
theorem c2343tl_closed : every (GhostNGram.checkLocal c2343M c2343S 2) c2343tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2343tll c2343tlr (by decide +kernel) c2343tll_closed c2343tlr_closed
theorem c2343trl_closed : every (GhostNGram.checkLocal c2343M c2343S 2) c2343trl.values = true := by
  decide +kernel
theorem c2343trr_closed : every (GhostNGram.checkLocal c2343M c2343S 2) c2343trr.values = true := by
  decide +kernel
theorem c2343tr_closed : every (GhostNGram.checkLocal c2343M c2343S 2) c2343tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c2343trl c2343trr (by decide +kernel) c2343trl_closed c2343trr_closed
theorem c2343t_closed : every (GhostNGram.checkLocal c2343M c2343S 2) c2343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c2343tl c2343tr (by decide +kernel) c2343tl_closed c2343tr_closed
noncomputable def c2343 : VerifiedNonhalting4 := ⟨c2343M,
  GhostNGram.check_neverHalts c2343M c2343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2343t_closed)⟩
noncomputable def c2344M : Machine 4 := unpackMachine4 1033357277
noncomputable def c2344tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf31003c4cc31300c40c3103cc43cf00033030f0000c000f0033c00031
noncomputable def c2344tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f343032c3c34cf0d00f370c0d33034c00d00037000d030340f0d
noncomputable def c2344tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c2344tll c2344tlr
noncomputable def c2344trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0ce0c3383c0e0c0380c0e0033833f2ccfc83f320f0cb3c32cfcc8000e
noncomputable def c2344trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccccf33030cccc330f0cc0033300cc0fce333383cce33f383033
noncomputable def c2344tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c2344trl c2344trr
noncomputable def c2344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2344tl c2344tr
noncomputable def c2344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c2344t⟩
theorem c2344tll_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344tll.values = true := by
  decide +kernel
theorem c2344tlr_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344tlr.values = true := by
  decide +kernel
theorem c2344tl_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c2344tll c2344tlr (by decide +kernel) c2344tll_closed c2344tlr_closed
theorem c2344trl_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344trl.values = true := by
  decide +kernel
theorem c2344trr_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344trr.values = true := by
  decide +kernel
theorem c2344tr_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c2344trl c2344trr (by decide +kernel) c2344trl_closed c2344trr_closed
theorem c2344t_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2344tl c2344tr (by decide +kernel) c2344tl_closed c2344tr_closed
noncomputable def c2344 : VerifiedNonhalting4 := ⟨c2344M,
  GhostNGram.check_neverHalts c2344M c2344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2344t_closed)⟩
noncomputable def c2345M : Machine 4 := unpackMachine4 1033357337
noncomputable def c2345tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf0cc3c00cf00f3c33330000c003300ccc030f0
noncomputable def c2345tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4c33133cc4c031303300ccc33330cc31
noncomputable def c2345tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c2345tlll c2345tllr
noncomputable def c2345tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3030d300370c0d33034c3f1033c4ccf100fc7000d
noncomputable def c2345tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f34cccd00f340ccdc3c34cf0dc03370ccd
noncomputable def c2345tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c2345tlrl c2345tlrr
noncomputable def c2345tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c2345tll c2345tlr
noncomputable def c2345trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300ecf3cb33f20c03b3f32cc0cb3c32ccccb30f2
noncomputable def c2345trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc338c0ce0c3383f0ecf038330eccc3b3f0e
noncomputable def c2345trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c2345trll c2345trlr
noncomputable def c2345trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c330c0cf3033330cccfce0f33b3cce30f38c033
noncomputable def c2345trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccccf330fccf333300cccc3330cccc0f33
noncomputable def c2345trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212019) c2345trrl c2345trrr
noncomputable def c2345tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c2345trl c2345trr
noncomputable def c2345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c2345tl c2345tr
noncomputable def c2345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2345t⟩
theorem c2345tlll_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345tlll.values = true := by
  decide +kernel
theorem c2345tllr_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345tllr.values = true := by
  decide +kernel
theorem c2345tll_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c2345tlll c2345tllr (by decide +kernel) c2345tlll_closed c2345tllr_closed
theorem c2345tlrl_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345tlrl.values = true := by
  decide +kernel
theorem c2345tlrr_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345tlrr.values = true := by
  decide +kernel
theorem c2345tlr_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c2345tlrl c2345tlrr (by decide +kernel) c2345tlrl_closed c2345tlrr_closed
theorem c2345tl_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c2345tll c2345tlr (by decide +kernel) c2345tll_closed c2345tlr_closed
theorem c2345trll_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345trll.values = true := by
  decide +kernel
theorem c2345trlr_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345trlr.values = true := by
  decide +kernel
theorem c2345trl_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c2345trll c2345trlr (by decide +kernel) c2345trll_closed c2345trlr_closed
theorem c2345trrl_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345trrl.values = true := by
  decide +kernel
theorem c2345trrr_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345trrr.values = true := by
  decide +kernel
theorem c2345trr_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212019) c2345trrl c2345trrr (by decide +kernel) c2345trrl_closed c2345trrr_closed
theorem c2345tr_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c2345trl c2345trr (by decide +kernel) c2345trl_closed c2345trr_closed
theorem c2345t_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c2345tl c2345tr (by decide +kernel) c2345tl_closed c2345tr_closed
noncomputable def c2345 : VerifiedNonhalting4 := ⟨c2345M,
  GhostNGram.check_neverHalts c2345M c2345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2345t_closed)⟩
noncomputable def c2346M : Machine 4 := unpackMachine4 1033357357
noncomputable def c2346tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f1c0034cf3100cc4c331003c400cc300c40cf0000c030f00f3c0cc31
noncomputable def c2346tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3703cdc03340ccdc33370f0d33c37030dc3034cc0d30c3400cd
noncomputable def c2346tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c2346tll c2346tlr
noncomputable def c2346trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033830ceccfc8300e0f03b30f20f3cb3f32cf0cb33320c3cb3cf2
noncomputable def c2346trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccccf330f0cc033330cccc0330c0ccc3ce0f33803ce33f38cc33
noncomputable def c2346tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c2346trl c2346trr
noncomputable def c2346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2346tl c2346tr
noncomputable def c2346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2346t⟩
theorem c2346tll_closed : every (GhostNGram.checkLocal c2346M c2346S 2) c2346tll.values = true := by
  decide +kernel
theorem c2346tlr_closed : every (GhostNGram.checkLocal c2346M c2346S 2) c2346tlr.values = true := by
  decide +kernel
theorem c2346tl_closed : every (GhostNGram.checkLocal c2346M c2346S 2) c2346tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c2346tll c2346tlr (by decide +kernel) c2346tll_closed c2346tlr_closed
theorem c2346trl_closed : every (GhostNGram.checkLocal c2346M c2346S 2) c2346trl.values = true := by
  decide +kernel
theorem c2346trr_closed : every (GhostNGram.checkLocal c2346M c2346S 2) c2346trr.values = true := by
  decide +kernel
theorem c2346tr_closed : every (GhostNGram.checkLocal c2346M c2346S 2) c2346tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c2346trl c2346trr (by decide +kernel) c2346trl_closed c2346trr_closed
theorem c2346t_closed : every (GhostNGram.checkLocal c2346M c2346S 2) c2346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2346tl c2346tr (by decide +kernel) c2346tl_closed c2346tr_closed
noncomputable def c2346 : VerifiedNonhalting4 := ⟨c2346M,
  GhostNGram.check_neverHalts c2346M c2346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2346t_closed)⟩
noncomputable def c2347M : Machine 4 := unpackMachine4 1033357377
noncomputable def c2347tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc7000d30cc4cf31003c400cc300c40cf0000c030f00f3c0cc31
noncomputable def c2347tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f373032c333403cdc0f370f0d33c37030dc3034cc0d30c3700cd
noncomputable def c2347tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c2347tll c2347tlr
noncomputable def c2347trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0383c0eccfc80ff2cffc80cf2cf3cb3f3200ccb3332cc3c803f2
noncomputable def c2347trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccccf33330cc3c3330ccccfce300cc3cce0c338ccce30f383033
noncomputable def c2347tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c2347trl c2347trr
noncomputable def c2347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2347tl c2347tr
noncomputable def c2347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2347t⟩
theorem c2347tll_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347tll.values = true := by
  decide +kernel
theorem c2347tlr_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347tlr.values = true := by
  decide +kernel
theorem c2347tl_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c2347tll c2347tlr (by decide +kernel) c2347tll_closed c2347tlr_closed
theorem c2347trl_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347trl.values = true := by
  decide +kernel
theorem c2347trr_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347trr.values = true := by
  decide +kernel
theorem c2347tr_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c2347trl c2347trr (by decide +kernel) c2347trl_closed c2347trr_closed
theorem c2347t_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2347tl c2347tr (by decide +kernel) c2347tl_closed c2347tr_closed
noncomputable def c2347 : VerifiedNonhalting4 := ⟨c2347M,
  GhostNGram.check_neverHalts c2347M c2347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2347t_closed)⟩
noncomputable def c2348M : Machine 4 := unpackMachine4 1033357397
noncomputable def c2348tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf100fc4cc3130cc4cf310f3c000cc000c030f0033c0c031
noncomputable def c2348tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cdc0f34cf0dc03370ccdc0c34c30d300370c0d330370f0d
noncomputable def c2348tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c2348tll c2348tlr
noncomputable def c2348trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ce33338300e0f038c0cecc3cb3cf2cf0cb3332cfccb33f2
noncomputable def c2348trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ccc033330ccc0f330c0cccc3330f38cfce300cc3c33
noncomputable def c2348tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c2348trl c2348trr
noncomputable def c2348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2348tl c2348tr
noncomputable def c2348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2348t⟩
theorem c2348tll_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348tll.values = true := by
  decide +kernel
theorem c2348tlr_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348tlr.values = true := by
  decide +kernel
theorem c2348tl_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c2348tll c2348tlr (by decide +kernel) c2348tll_closed c2348tlr_closed
theorem c2348trl_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348trl.values = true := by
  decide +kernel
theorem c2348trr_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348trr.values = true := by
  decide +kernel
theorem c2348tr_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c2348trl c2348trr (by decide +kernel) c2348trl_closed c2348trr_closed
theorem c2348t_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2348tl c2348tr (by decide +kernel) c2348tl_closed c2348tr_closed
noncomputable def c2348 : VerifiedNonhalting4 := ⟨c2348M,
  GhostNGram.check_neverHalts c2348M c2348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2348t_closed)⟩
noncomputable def c2349M : Machine 4 := unpackMachine4 1033357477
noncomputable def c2349tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc4c031330c43cf0000c030f0033c000fc
noncomputable def c2349tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf370f0d33c370c0d00fc7000d30034cc0d
noncomputable def c2349tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2349tll c2349tlr
noncomputable def c2349trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3383c0e3033b33f2cc0cb3c32cfcc8300e
noncomputable def c2349trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ccc3c3303ccc30330f338cfce300cccc33
noncomputable def c2349tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c2349trl c2349trr
noncomputable def c2349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c2349tl c2349tr
noncomputable def c2349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c2349t⟩
theorem c2349tll_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349tll.values = true := by
  decide +kernel
theorem c2349tlr_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349tlr.values = true := by
  decide +kernel
theorem c2349tl_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2349tll c2349tlr (by decide +kernel) c2349tll_closed c2349tlr_closed
theorem c2349trl_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349trl.values = true := by
  decide +kernel
theorem c2349trr_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349trr.values = true := by
  decide +kernel
theorem c2349tr_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c2349trl c2349trr (by decide +kernel) c2349trl_closed c2349trr_closed
theorem c2349t_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c2349tl c2349tr (by decide +kernel) c2349tl_closed c2349tr_closed
noncomputable def c2349 : VerifiedNonhalting4 := ⟨c2349M,
  GhostNGram.check_neverHalts c2349M c2349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2349t_closed)⟩
noncomputable def c2350M : Machine 4 := unpackMachine4 1033357537
noncomputable def c2350tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf100fc4c331300c4cc3133cc403f0003f00cf0000c030f00f3c00cfc
noncomputable def c2350tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3334cccd33c3700cd30337030d30c370c0dc0034c00d330370f0d
noncomputable def c2350tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2350tll c2350tlr
noncomputable def c2350trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033830ceccfc8300e0f03b3f32cc3cb3c32c0f373032ccccb3cf2
noncomputable def c2350trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccccf330f0ccc3330ccccc0330c0cc33ce0f338c3ce33f38cc33
noncomputable def c2350tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c2350trl c2350trr
noncomputable def c2350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c2350tl c2350tr
noncomputable def c2350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2350t⟩
theorem c2350tll_closed : every (GhostNGram.checkLocal c2350M c2350S 2) c2350tll.values = true := by
  decide +kernel
theorem c2350tlr_closed : every (GhostNGram.checkLocal c2350M c2350S 2) c2350tlr.values = true := by
  decide +kernel
theorem c2350tl_closed : every (GhostNGram.checkLocal c2350M c2350S 2) c2350tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2350tll c2350tlr (by decide +kernel) c2350tll_closed c2350tlr_closed
theorem c2350trl_closed : every (GhostNGram.checkLocal c2350M c2350S 2) c2350trl.values = true := by
  decide +kernel
theorem c2350trr_closed : every (GhostNGram.checkLocal c2350M c2350S 2) c2350trr.values = true := by
  decide +kernel
theorem c2350tr_closed : every (GhostNGram.checkLocal c2350M c2350S 2) c2350tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c2350trl c2350trr (by decide +kernel) c2350trl_closed c2350trr_closed
theorem c2350t_closed : every (GhostNGram.checkLocal c2350M c2350S 2) c2350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c2350tl c2350tr (by decide +kernel) c2350tl_closed c2350tr_closed
noncomputable def c2350 : VerifiedNonhalting4 := ⟨c2350M,
  GhostNGram.check_neverHalts c2350M c2350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2350t_closed)⟩
noncomputable def c2351M : Machine 4 := unpackMachine4 1033357557
noncomputable def c2351tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc4c031330c43cf0000c030f0033c000fc
noncomputable def c2351tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf370f0d33c370c0d00fc7000d30034cc0d
noncomputable def c2351tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2351tll c2351tlr
noncomputable def c2351trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3383c0e3033b33f2cc0cb3c32cfcc8300e
noncomputable def c2351trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ccc3c3303ccc30330f338cfce300cccc33
noncomputable def c2351tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c2351trl c2351trr
noncomputable def c2351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c2351tl c2351tr
noncomputable def c2351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c2351t⟩
theorem c2351tll_closed : every (GhostNGram.checkLocal c2351M c2351S 2) c2351tll.values = true := by
  decide +kernel
theorem c2351tlr_closed : every (GhostNGram.checkLocal c2351M c2351S 2) c2351tlr.values = true := by
  decide +kernel
theorem c2351tl_closed : every (GhostNGram.checkLocal c2351M c2351S 2) c2351tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2351tll c2351tlr (by decide +kernel) c2351tll_closed c2351tlr_closed
theorem c2351trl_closed : every (GhostNGram.checkLocal c2351M c2351S 2) c2351trl.values = true := by
  decide +kernel
theorem c2351trr_closed : every (GhostNGram.checkLocal c2351M c2351S 2) c2351trr.values = true := by
  decide +kernel
theorem c2351tr_closed : every (GhostNGram.checkLocal c2351M c2351S 2) c2351tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c2351trl c2351trr (by decide +kernel) c2351trl_closed c2351trr_closed
theorem c2351t_closed : every (GhostNGram.checkLocal c2351M c2351S 2) c2351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c2351tl c2351tr (by decide +kernel) c2351tl_closed c2351tr_closed
noncomputable def c2351 : VerifiedNonhalting4 := ⟨c2351M,
  GhostNGram.check_neverHalts c2351M c2351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2351t_closed)⟩
noncomputable def c2352M : Machine 4 := unpackMachine4 1033357577
noncomputable def c2352tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1300c4cc3133cc43cf0000c030f0033c000fc
noncomputable def c2352tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fcd33c3403cdc0f34cc0dc0034c00dc30370f0d
noncomputable def c2352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c2352tll c2352tlr
noncomputable def c2352trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cecffc8300e0f03b33f2cf0cb3f3200fc80ff2
noncomputable def c2352trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf33330cc3c3303cccc033333383cce33f383033
noncomputable def c2352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c2352trl c2352trr
noncomputable def c2352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2352tl c2352tr
noncomputable def c2352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2352t⟩
theorem c2352tll_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352tll.values = true := by
  decide +kernel
theorem c2352tlr_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352tlr.values = true := by
  decide +kernel
theorem c2352tl_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c2352tll c2352tlr (by decide +kernel) c2352tll_closed c2352tlr_closed
theorem c2352trl_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352trl.values = true := by
  decide +kernel
theorem c2352trr_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352trr.values = true := by
  decide +kernel
theorem c2352tr_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c2352trl c2352trr (by decide +kernel) c2352trl_closed c2352trr_closed
theorem c2352t_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2352tl c2352tr (by decide +kernel) c2352tl_closed c2352tr_closed
noncomputable def c2352 : VerifiedNonhalting4 := ⟨c2352M,
  GhostNGram.check_neverHalts c2352M c2352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2352t_closed)⟩
noncomputable def c2353M : Machine 4 := unpackMachine4 1033357597
noncomputable def c2353tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc40ff133cc4cc3130cc400f1033f00ff0003f00cf0000c030f00f3c0c031
noncomputable def c2353tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f34c3cd33334c0cdc333403cd33c34c30dc3c34cc0d300370c0dc0c3700cd
noncomputable def c2353tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c2353tll c2353tlr
noncomputable def c2353trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc338ccce0f03b3ff20c038c0cecf3cb3f32cc3cb3c3233f373032ccccb33f2
noncomputable def c2353trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccc03f303cccc3330cccccf33330ccc0330c0cccfce30f3833ce0ff383c33
noncomputable def c2353tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c2353trl c2353trr
noncomputable def c2353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200653) c2353tl c2353tr
noncomputable def c2353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2353t⟩
theorem c2353tll_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tll.values = true := by
  decide +kernel
theorem c2353tlr_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tlr.values = true := by
  decide +kernel
theorem c2353tl_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c2353tll c2353tlr (by decide +kernel) c2353tll_closed c2353tlr_closed
theorem c2353trl_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353trl.values = true := by
  decide +kernel
theorem c2353trr_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353trr.values = true := by
  decide +kernel
theorem c2353tr_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c2353trl c2353trr (by decide +kernel) c2353trl_closed c2353trr_closed
theorem c2353t_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200653) c2353tl c2353tr (by decide +kernel) c2353tl_closed c2353tr_closed
noncomputable def c2353 : VerifiedNonhalting4 := ⟨c2353M,
  GhostNGram.check_neverHalts c2353M c2353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2353t_closed)⟩
noncomputable def c2354M : Machine 4 := unpackMachine4 1097357217
noncomputable def c2354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0330338c0ef03b0ce0034cf1f3c40f100c3031c3c4c32
noncomputable def c2354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2354t⟩
theorem c2354t_closed : every (GhostNGram.checkLocal c2354M c2354S 1) c2354t.values = true := by
  decide +kernel
noncomputable def c2354 : VerifiedNonhalting4 := ⟨c2354M,
  GhostNGram.check_neverHalts c2354M c2354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2354t_closed)⟩
noncomputable def c2355M : Machine 4 := unpackMachine4 8905357217
noncomputable def c2355tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc73f30300c4cc31cccc00f30000c003300ccc03f30
noncomputable def c2355tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33037000d300370c0d333c4c3f1003c4c0f1033c4cff1
noncomputable def c2355tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c2355tlll c2355tllr
noncomputable def c2355tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f370ccd3333703cdc0334c0cd30c370f0d33c340ccd
noncomputable def c2355tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff2cc3cb3cf2ccfcb333233f373032cf0cb3f32
noncomputable def c2355tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200653) c2355tlrl c2355tlrr
noncomputable def c2355tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c2355tll c2355tlr
noncomputable def c2355trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333b3f0e3033b30ce0cc3b330ecc0383c0ecf0383f0e
noncomputable def c2355trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c330c0cf3033330cf3fce30f3b33ce33f38c033
noncomputable def c2355trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c2355trll c2355trlr
noncomputable def c2355trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cf3f330c3cf30f3ccccccf3300cccc3330cccc3f33
noncomputable def c2355trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cf0333ccccf00f3c00cfcf3cc03f303fccc0cf
noncomputable def c2355trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c2355trrl c2355trrr
noncomputable def c2355tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212019) c2355trl c2355trr
noncomputable def c2355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2355tl c2355tr
noncomputable def c2355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2355t⟩
theorem c2355tlll_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355tlll.values = true := by
  decide +kernel
theorem c2355tllr_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355tllr.values = true := by
  decide +kernel
theorem c2355tll_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c2355tlll c2355tllr (by decide +kernel) c2355tlll_closed c2355tllr_closed
theorem c2355tlrl_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355tlrl.values = true := by
  decide +kernel
theorem c2355tlrr_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355tlrr.values = true := by
  decide +kernel
theorem c2355tlr_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200653) c2355tlrl c2355tlrr (by decide +kernel) c2355tlrl_closed c2355tlrr_closed
theorem c2355tl_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c2355tll c2355tlr (by decide +kernel) c2355tll_closed c2355tlr_closed
theorem c2355trll_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355trll.values = true := by
  decide +kernel
theorem c2355trlr_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355trlr.values = true := by
  decide +kernel
theorem c2355trl_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c2355trll c2355trlr (by decide +kernel) c2355trll_closed c2355trlr_closed
theorem c2355trrl_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355trrl.values = true := by
  decide +kernel
theorem c2355trrr_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355trrr.values = true := by
  decide +kernel
theorem c2355trr_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c2355trrl c2355trrr (by decide +kernel) c2355trrl_closed c2355trrr_closed
theorem c2355tr_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212019) c2355trl c2355trr (by decide +kernel) c2355trl_closed c2355trr_closed
theorem c2355t_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2355tl c2355tr (by decide +kernel) c2355tl_closed c2355tr_closed
noncomputable def c2355 : VerifiedNonhalting4 := ⟨c2355M,
  GhostNGram.check_neverHalts c2355M c2355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2355t_closed)⟩
noncomputable def c2356M : Machine 4 := unpackMachine4 21705357217
noncomputable def c2356tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cd33f37000d30334cccd300c400f1000c003f003fc00ff1
noncomputable def c2356tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc3f330c3cc0cff0ff38c0330c038c0ce0cf383333
noncomputable def c2356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2356tl c2356tr
noncomputable def c2356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2356t⟩
theorem c2356tl_closed : every (GhostNGram.checkLocal c2356M c2356S 2) c2356tl.values = true := by
  decide +kernel
theorem c2356tr_closed : every (GhostNGram.checkLocal c2356M c2356S 2) c2356tr.values = true := by
  decide +kernel
theorem c2356t_closed : every (GhostNGram.checkLocal c2356M c2356S 2) c2356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2356tl c2356tr (by decide +kernel) c2356tl_closed c2356tr_closed
noncomputable def c2356 : VerifiedNonhalting4 := ⟨c2356M,
  GhostNGram.check_neverHalts c2356M c2356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2356t_closed)⟩
noncomputable def c2357M : Machine 4 := unpackMachine4 521373297
noncomputable def c2357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33b003303b0fd30c80ce00f40f1c3c4c0c00c0c30c0c40fd
noncomputable def c2357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2357t⟩
theorem c2357t_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357t.values = true := by
  decide +kernel
noncomputable def c2357 : VerifiedNonhalting4 := ⟨c2357M,
  GhostNGram.check_neverHalts c2357M c2357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2357t_closed)⟩
noncomputable def c2358M : Machine 4 := unpackMachine4 1161373297
noncomputable def c2358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f70f100f703100c0c3030300f1
noncomputable def c2358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc3cecf380ce30c8cf2303b0ce
noncomputable def c2358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2358tl c2358tr
noncomputable def c2358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2358t⟩
theorem c2358tl_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358tl.values = true := by
  decide +kernel
theorem c2358tr_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358tr.values = true := by
  decide +kernel
theorem c2358t_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2358tl c2358tr (by decide +kernel) c2358tl_closed c2358tr_closed
noncomputable def c2358 : VerifiedNonhalting4 := ⟨c2358M,
  GhostNGram.check_neverHalts c2358M c2358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2358t_closed)⟩
noncomputable def c2359M : Machine 4 := unpackMachine4 7689373397
noncomputable def c2359tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c730f1303c400f1c03c7c0f1300c430300c030c030000c30030f00c3c031
noncomputable def c2359tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc003cc0ce3c03bf00ef033b30320c03800fdfc3c7003dc03f7300e
noncomputable def c2359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c2359tl c2359tr
noncomputable def c2359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2359t⟩
theorem c2359tl_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359tl.values = true := by
  decide +kernel
theorem c2359tr_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359tr.values = true := by
  decide +kernel
theorem c2359t_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c2359tl c2359tr (by decide +kernel) c2359tl_closed c2359tr_closed
noncomputable def c2359 : VerifiedNonhalting4 := ⟨c2359M,
  GhostNGram.check_neverHalts c2359M c2359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2359t_closed)⟩
noncomputable def c2360M : Machine 4 := unpackMachine4 201373497
noncomputable def c2360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c803d03f70fdc0c40f100c0c3030f30f1
noncomputable def c2360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f3ce3f3bfce033b0ce33cbcf230383ce
noncomputable def c2360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2360tl c2360tr
noncomputable def c2360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2360t⟩
theorem c2360tl_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360tl.values = true := by
  decide +kernel
theorem c2360tr_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360tr.values = true := by
  decide +kernel
theorem c2360t_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2360tl c2360tr (by decide +kernel) c2360tl_closed c2360tr_closed
noncomputable def c2360 : VerifiedNonhalting4 := ⟨c2360M,
  GhostNGram.check_neverHalts c2360M c2360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2360t_closed)⟩
noncomputable def c2361M : Machine 4 := unpackMachine4 7689373597
noncomputable def c2361tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c7c3300c0f30330000c0303000cc0c330
noncomputable def c2361tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c4ccf1f33c40cf1c03c4c0f1f03c70cf1
noncomputable def c2361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2361tll c2361tlr
noncomputable def c2361tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc033fc0ce0033ff30eccc38f30e3033b300ecc0c8300e003f4fcf1ff3c7003dc03f4330e
noncomputable def c2361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c2361tl c2361tr
noncomputable def c2361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2361t⟩
theorem c2361tll_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tll.values = true := by
  decide +kernel
theorem c2361tlr_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tlr.values = true := by
  decide +kernel
theorem c2361tl_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2361tll c2361tlr (by decide +kernel) c2361tll_closed c2361tlr_closed
theorem c2361tr_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tr.values = true := by
  decide +kernel
theorem c2361t_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c2361tl c2361tr (by decide +kernel) c2361tl_closed c2361tr_closed
noncomputable def c2361 : VerifiedNonhalting4 := ⟨c2361M,
  GhostNGram.check_neverHalts c2361M c2361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2361t_closed)⟩
noncomputable def c2362M : Machine 4 := unpackMachine4 1481397217
noncomputable def c2362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c3200f40fdc3f70f133c703100c303003c7cf1
noncomputable def c2362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303f3ce3f3bfce033b0cef3c8c0ef0383ce
noncomputable def c2362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2362tl c2362tr
noncomputable def c2362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2362t⟩
theorem c2362tl_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362tl.values = true := by
  decide +kernel
theorem c2362tr_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362tr.values = true := by
  decide +kernel
theorem c2362t_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2362tl c2362tr (by decide +kernel) c2362tl_closed c2362tr_closed
noncomputable def c2362 : VerifiedNonhalting4 := ⟨c2362M,
  GhostNGram.check_neverHalts c2362M c2362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2362t_closed)⟩
noncomputable def c2363M : Machine 4 := unpackMachine4 14281397217
noncomputable def c2363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c32c3f4cfdf3f70f100f703100c3c3003c40fd
noncomputable def c2363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcfceff38c03c3383cef3c8c0e033b3ce
noncomputable def c2363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2363tl c2363tr
noncomputable def c2363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2363t⟩
theorem c2363tl_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tl.values = true := by
  decide +kernel
theorem c2363tr_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tr.values = true := by
  decide +kernel
theorem c2363t_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2363tl c2363tr (by decide +kernel) c2363tl_closed c2363tr_closed
noncomputable def c2363 : VerifiedNonhalting4 := ⟨c2363M,
  GhostNGram.check_neverHalts c2363M c2363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2363t_closed)⟩
noncomputable def c2364M : Machine 4 := unpackMachine4 393397297
noncomputable def c2364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c700c00c30300033031
noncomputable def c2364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f0ce000fc0e00f4c3230380ce
noncomputable def c2364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2364tl c2364tr
noncomputable def c2364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2364t⟩
theorem c2364tl_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tl.values = true := by
  decide +kernel
theorem c2364tr_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tr.values = true := by
  decide +kernel
theorem c2364t_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2364tl c2364tr (by decide +kernel) c2364tl_closed c2364tr_closed
noncomputable def c2364 : VerifiedNonhalting4 := ⟨c2364M,
  GhostNGram.check_neverHalts c2364M c2364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2364t_closed)⟩
noncomputable def c2365M : Machine 4 := unpackMachine4 393397337
noncomputable def c2365tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c7c0f1f00c400f1c03c4000cc0030c030000c30030f00c0c031
noncomputable def c2365tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf033830033c03bf00e3033b30320c03bf0f1cc3c4f0f1c00f7300e
noncomputable def c2365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c2365tl c2365tr
noncomputable def c2365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2365t⟩
theorem c2365tl_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tl.values = true := by
  decide +kernel
theorem c2365tr_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tr.values = true := by
  decide +kernel
theorem c2365t_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c2365tl c2365tr (by decide +kernel) c2365tl_closed c2365tr_closed
noncomputable def c2365 : VerifiedNonhalting4 := ⟨c2365M,
  GhostNGram.check_neverHalts c2365M c2365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2365t_closed)⟩
noncomputable def c2366M : Machine 4 := unpackMachine4 393397557
noncomputable def c2366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03033b0ce303803d30cbc0e33c40f1c3c703c00c003cc0c7cf1
noncomputable def c2366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2366t⟩
theorem c2366t_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366t.values = true := by
  decide +kernel
noncomputable def c2366 : VerifiedNonhalting4 := ⟨c2366M,
  GhostNGram.check_neverHalts c2366M c2366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2366t_closed)⟩
noncomputable def c2367M : Machine 4 := unpackMachine4 8265397217
noncomputable def c2367tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c730f1c03c4c0f1f03c4c031f00c4c030000c30030f00c000f1
noncomputable def c2367tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f000f3033bc0ce0c00f300e3c03b3032fc3c7003d0c03bf00e
noncomputable def c2367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c2367tl c2367tr
noncomputable def c2367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2367t⟩
theorem c2367tl_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367tl.values = true := by
  decide +kernel
theorem c2367tr_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367tr.values = true := by
  decide +kernel
theorem c2367t_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c2367tl c2367tr (by decide +kernel) c2367tl_closed c2367tr_closed
noncomputable def c2367 : VerifiedNonhalting4 := ⟨c2367M,
  GhostNGram.check_neverHalts c2367M c2367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2367t_closed)⟩
noncomputable def c2368M : Machine 4 := unpackMachine4 4553397217
noncomputable def c2368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c32c3f4cfdf3f70f100f703100c3c3003c40fd
noncomputable def c2368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cfceff38c33c3383cef3c8c0e033b3ce
noncomputable def c2368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2368tl c2368tr
noncomputable def c2368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2368t⟩
theorem c2368tl_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tl.values = true := by
  decide +kernel
theorem c2368tr_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tr.values = true := by
  decide +kernel
theorem c2368t_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2368tl c2368tr (by decide +kernel) c2368tl_closed c2368tr_closed
noncomputable def c2368 : VerifiedNonhalting4 := ⟨c2368M,
  GhostNGram.check_neverHalts c2368M c2368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2368t_closed)⟩
noncomputable def c2369M : Machine 4 := unpackMachine4 1033397337
noncomputable def c2369tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf1033c70cf1303c400f1c03c7c0f1c0333c330003330330000c0033030cc0c031
noncomputable def c2369tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30333033bc0ce3cc38330eccc3bf30e0c03b003dcc0c8fcf10f3c73cf1ff3c7300e
noncomputable def c2369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c2369tl c2369tr
noncomputable def c2369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2369t⟩
theorem c2369tl_closed : every (GhostNGram.checkLocal c2369M c2369S 2) c2369tl.values = true := by
  decide +kernel
theorem c2369tr_closed : every (GhostNGram.checkLocal c2369M c2369S 2) c2369tr.values = true := by
  decide +kernel
theorem c2369t_closed : every (GhostNGram.checkLocal c2369M c2369S 2) c2369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c2369tl c2369tr (by decide +kernel) c2369tl_closed c2369tr_closed
noncomputable def c2369 : VerifiedNonhalting4 := ⟨c2369M,
  GhostNGram.check_neverHalts c2369M c2369S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2369t_closed)⟩
noncomputable def c2370M : Machine 4 := unpackMachine4 1033397557
noncomputable def c2370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc703100c00fcc3f00f1
noncomputable def c2370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c338ccef338c0e00f703d30c80ce
noncomputable def c2370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2370tl c2370tr
noncomputable def c2370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2370t⟩
theorem c2370tl_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tl.values = true := by
  decide +kernel
theorem c2370tr_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tr.values = true := by
  decide +kernel
theorem c2370t_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2370tl c2370tr (by decide +kernel) c2370tl_closed c2370tr_closed
noncomputable def c2370 : VerifiedNonhalting4 := ⟨c2370M,
  GhostNGram.check_neverHalts c2370M c2370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2370t_closed)⟩
noncomputable def c2371M : Machine 4 := unpackMachine4 8905397217
noncomputable def c2371tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf1333c7ccf1033c4c0f1f03c70cf1003c7c330300c70330000c0033030cc300f1
noncomputable def c2371tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300cf0c0cc00cf30338f30efcc3bc0ce0cc38300ecc03b003d3f3c7fcf1cc0cb330e
noncomputable def c2371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c2371tl c2371tr
noncomputable def c2371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2371t⟩
theorem c2371tl_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371tl.values = true := by
  decide +kernel
theorem c2371tr_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371tr.values = true := by
  decide +kernel
theorem c2371t_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c2371tl c2371tr (by decide +kernel) c2371tl_closed c2371tr_closed
noncomputable def c2371 : VerifiedNonhalting4 := ⟨c2371M,
  GhostNGram.check_neverHalts c2371M c2371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2371t_closed)⟩
noncomputable def c2372M : Machine 4 := unpackMachine4 1289413297
noncomputable def c2372tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc4c031003c400cc000c0c0f03c3c00fcc
noncomputable def c2372tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3cf0ce0003c300ef00f433fdcc0c8c0ce
noncomputable def c2372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c2372tl c2372tr
noncomputable def c2372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3300), c2372t⟩
theorem c2372tl_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tl.values = true := by
  decide +kernel
theorem c2372tr_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tr.values = true := by
  decide +kernel
theorem c2372t_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c2372tl c2372tr (by decide +kernel) c2372tl_closed c2372tr_closed
noncomputable def c2372 : VerifiedNonhalting4 := ⟨c2372M,
  GhostNGram.check_neverHalts c2372M c2372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2372t_closed)⟩
noncomputable def c2373M : Machine 4 := unpackMachine4 14089413297
noncomputable def c2373tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x56d775da8001d70007f6a0000bd00015da8000051fdb5da800000dd771180000000000018075d1700000180000006d7711800000005771714
noncomputable def c2373tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xfb6bb89500000aee2328100000fb7ed281000aa00000281000001fdbf6b8000aa00019dc8001d70001546c0000000003281
noncomputable def c2373tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25190423976) c2373tll c2373tlr
noncomputable def c2373trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xaa00fedafd0000e00fedfdd017aa00000ae500005002bb8f5000aaaeebbac50155200000c9d000050033bea9000aafb6bbac503ae800003fdd
noncomputable def c2373trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3ae800000bd7000bd0001956e0000e002bbbc7000aa00007916000050000050e000056d77150e00005dd77150e000051fdbf536
noncomputable def c2373tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23386096927618) c2373trl c2373trr
noncomputable def c2373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2934683797) c2373tl c2373tr
noncomputable def c2373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 5 0x1fdbf0007faeebbfb6bb002bb00019dd7756d7751fdb500015dd7716d77100fed0000300000), (unpackWindows 7 4 5 0xbd001d70000e000aa03ae80000500000), c2373t⟩
theorem c2373tll_closed : every (GhostNGram.checkLocal c2373M c2373S 3) c2373tll.values = true := by
  decide +kernel
theorem c2373tlr_closed : every (GhostNGram.checkLocal c2373M c2373S 3) c2373tlr.values = true := by
  decide +kernel
theorem c2373tl_closed : every (GhostNGram.checkLocal c2373M c2373S 3) c2373tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25190423976) c2373tll c2373tlr (by decide +kernel) c2373tll_closed c2373tlr_closed
theorem c2373trl_closed : every (GhostNGram.checkLocal c2373M c2373S 3) c2373trl.values = true := by
  decide +kernel
theorem c2373trr_closed : every (GhostNGram.checkLocal c2373M c2373S 3) c2373trr.values = true := by
  decide +kernel
theorem c2373tr_closed : every (GhostNGram.checkLocal c2373M c2373S 3) c2373tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23386096927618) c2373trl c2373trr (by decide +kernel) c2373trl_closed c2373trr_closed
theorem c2373t_closed : every (GhostNGram.checkLocal c2373M c2373S 3) c2373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2934683797) c2373tl c2373tr (by decide +kernel) c2373tl_closed c2373tr_closed
noncomputable def c2373 : VerifiedNonhalting4 := ⟨c2373M,
  GhostNGram.check_neverHalts c2373M c2373S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2373t_closed)⟩
noncomputable def c2374M : Machine 4 := unpackMachine4 73413397
noncomputable def c2374tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff1c00f400f103f30c0310cfc433f003fc0f0f0000c0c0f000fc03ff0
noncomputable def c2374tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff380f0330338f0ce0cf38cffdcc0c833fd303f4c3fd03ff4300e
noncomputable def c2374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c2374tl c2374tr
noncomputable def c2374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2374t⟩
theorem c2374tl_closed : every (GhostNGram.checkLocal c2374M c2374S 2) c2374tl.values = true := by
  decide +kernel
theorem c2374tr_closed : every (GhostNGram.checkLocal c2374M c2374S 2) c2374tr.values = true := by
  decide +kernel
theorem c2374t_closed : every (GhostNGram.checkLocal c2374M c2374S 2) c2374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c2374tl c2374tr (by decide +kernel) c2374tl_closed c2374tr_closed
noncomputable def c2374 : VerifiedNonhalting4 := ⟨c2374M,
  GhostNGram.check_neverHalts c2374M c2374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2374t_closed)⟩
noncomputable def c2375M : Machine 4 := unpackMachine4 137413397
noncomputable def c2375tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03d03fc7003d00fc4c031003c433f10ffc033f003fc030f0000c0c0f03c3c00fcc
noncomputable def c2375tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff380f033c338c0ce0c33833cecc0c80ffd33ff4c3fd303f403fd0cff4300e
noncomputable def c2375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c2375tl c2375tr
noncomputable def c2375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2375t⟩
theorem c2375tl_closed : every (GhostNGram.checkLocal c2375M c2375S 2) c2375tl.values = true := by
  decide +kernel
theorem c2375tr_closed : every (GhostNGram.checkLocal c2375M c2375S 2) c2375tr.values = true := by
  decide +kernel
theorem c2375t_closed : every (GhostNGram.checkLocal c2375M c2375S 2) c2375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c2375tl c2375tr (by decide +kernel) c2375tl_closed c2375tr_closed
noncomputable def c2375 : VerifiedNonhalting4 := ⟨c2375M,
  GhostNGram.check_neverHalts c2375M c2375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2375t_closed)⟩
noncomputable def c2376M : Machine 4 := unpackMachine4 201413397
noncomputable def c2376tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f400f10cfc40fcc000c0c0f03c3c0c031
noncomputable def c2376tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cc0ce3c3380ff20cff7303200fc8300e
noncomputable def c2376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c2376tl c2376tr
noncomputable def c2376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2376t⟩
theorem c2376tl_closed : every (GhostNGram.checkLocal c2376M c2376S 2) c2376tl.values = true := by
  decide +kernel
theorem c2376tr_closed : every (GhostNGram.checkLocal c2376M c2376S 2) c2376tr.values = true := by
  decide +kernel
theorem c2376t_closed : every (GhostNGram.checkLocal c2376M c2376S 2) c2376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c2376tl c2376tr (by decide +kernel) c2376tl_closed c2376tr_closed
noncomputable def c2376 : VerifiedNonhalting4 := ⟨c2376M,
  GhostNGram.check_neverHalts c2376M c2376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2376t_closed)⟩
noncomputable def c2377M : Machine 4 := unpackMachine4 393413397
noncomputable def c2377tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcc300c4f3f033fc0fff03c3c0ccf0000c00c30303c0fcf0
noncomputable def c2377tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3cf70c3df30f70f3d0ffc7003d33cc400f10cfc7c03d
noncomputable def c2377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c2377tll c2377tlr
noncomputable def c2377trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f32ccfc83ffdcc0cb3c320cff70ffdf33f703fdf0ff7cffd
noncomputable def c2377trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cf3ce33f38ffce3c338ccce0c0383c0e30338fcce
noncomputable def c2377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c2377trl c2377trr
noncomputable def c2377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c2377tl c2377tr
noncomputable def c2377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 4 3 2 0x3c3300), c2377t⟩
theorem c2377tll_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377tll.values = true := by
  decide +kernel
theorem c2377tlr_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377tlr.values = true := by
  decide +kernel
theorem c2377tl_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c2377tll c2377tlr (by decide +kernel) c2377tll_closed c2377tlr_closed
theorem c2377trl_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377trl.values = true := by
  decide +kernel
theorem c2377trr_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377trr.values = true := by
  decide +kernel
theorem c2377tr_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c2377trl c2377trr (by decide +kernel) c2377trl_closed c2377trr_closed
theorem c2377t_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c2377tl c2377tr (by decide +kernel) c2377tl_closed c2377tr_closed
noncomputable def c2377 : VerifiedNonhalting4 := ⟨c2377M,
  GhostNGram.check_neverHalts c2377M c2377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2377t_closed)⟩
noncomputable def c2378M : Machine 4 := unpackMachine4 457413397
noncomputable def c2378tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc0fcf00cfc00ff03c3c00cf0000c0c0f00c3c03cf0
noncomputable def c2378tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf7003d300f7c03d00fc433f1300c40c31003c40ff1
noncomputable def c2378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c2378tll c2378tlr
noncomputable def c2378trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc80ffd33ff7303200ff4c3fdf3cf4c0fd333f433fd
noncomputable def c2378trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf033f33833ce0ff380cce3033830ce3c3383cce
noncomputable def c2378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2378trl c2378trr
noncomputable def c2378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c2378tl c2378tr
noncomputable def c2378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c2378t⟩
theorem c2378tll_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378tll.values = true := by
  decide +kernel
theorem c2378tlr_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378tlr.values = true := by
  decide +kernel
theorem c2378tl_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c2378tll c2378tlr (by decide +kernel) c2378tll_closed c2378tlr_closed
theorem c2378trl_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378trl.values = true := by
  decide +kernel
theorem c2378trr_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378trr.values = true := by
  decide +kernel
theorem c2378tr_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2378trl c2378trr (by decide +kernel) c2378trl_closed c2378trr_closed
theorem c2378t_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c2378tl c2378tr (by decide +kernel) c2378tl_closed c2378tr_closed
noncomputable def c2378 : VerifiedNonhalting4 := ⟨c2378M,
  GhostNGram.check_neverHalts c2378M c2378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2378t_closed)⟩
noncomputable def c2379M : Machine 4 := unpackMachine4 521413397
noncomputable def c2379tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c4cf313ffc00fcc300c4fcf03cfc0f0f0000c0c0f0333c0cff0
noncomputable def c2379tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccfdc0ff70f3df3cf7c0fdf00f70c3d0cfc43ff1c00f7cc3d
noncomputable def c2379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2379tll c2379tlr
noncomputable def c2379trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f2ccfcb3c32cfcc800f20fff730320cff70ffdf3ff40c32
noncomputable def c2379trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffce03c0cfcce3cf38cfce30338f0cecffc8300e0f038ccce
noncomputable def c2379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2379trl c2379trr
noncomputable def c2379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c2379tl c2379tr
noncomputable def c2379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 4 3 2 0x3c3300), c2379t⟩
theorem c2379tll_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379tll.values = true := by
  decide +kernel
theorem c2379tlr_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379tlr.values = true := by
  decide +kernel
theorem c2379tl_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2379tll c2379tlr (by decide +kernel) c2379tll_closed c2379tlr_closed
theorem c2379trl_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379trl.values = true := by
  decide +kernel
theorem c2379trr_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379trr.values = true := by
  decide +kernel
theorem c2379tr_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2379trl c2379trr (by decide +kernel) c2379trl_closed c2379trr_closed
theorem c2379t_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c2379tl c2379tr (by decide +kernel) c2379tl_closed c2379tr_closed
noncomputable def c2379 : VerifiedNonhalting4 := ⟨c2379M,
  GhostNGram.check_neverHalts c2379M c2379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2379t_closed)⟩
noncomputable def c2380M : Machine 4 := unpackMachine4 585413397
noncomputable def c2380tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031330c4cff03ffc00fcc333c0fcf0000c0c0f03c3c0f3f0
noncomputable def c2380tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fdf33f7cc3dc3cf7cf3dc00f7c03d003c433f10ffc70c3d
noncomputable def c2380tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c2380tll c2380tlr
noncomputable def c2380trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff20c03b3c32cfccb33f2f3ff43ffdf0ff433fdc3ff73032
noncomputable def c2380trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cffce0000c0c033f338f3ce30338f0ce33338cfce
noncomputable def c2380tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c2380trl c2380trr
noncomputable def c2380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c2380tl c2380tr
noncomputable def c2380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 4 3 2 0x3c3300), c2380t⟩
theorem c2380tll_closed : every (GhostNGram.checkLocal c2380M c2380S 2) c2380tll.values = true := by
  decide +kernel
theorem c2380tlr_closed : every (GhostNGram.checkLocal c2380M c2380S 2) c2380tlr.values = true := by
  decide +kernel
theorem c2380tl_closed : every (GhostNGram.checkLocal c2380M c2380S 2) c2380tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c2380tll c2380tlr (by decide +kernel) c2380tll_closed c2380tlr_closed
theorem c2380trl_closed : every (GhostNGram.checkLocal c2380M c2380S 2) c2380trl.values = true := by
  decide +kernel
theorem c2380trr_closed : every (GhostNGram.checkLocal c2380M c2380S 2) c2380trr.values = true := by
  decide +kernel
theorem c2380tr_closed : every (GhostNGram.checkLocal c2380M c2380S 2) c2380tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c2380trl c2380trr (by decide +kernel) c2380trl_closed c2380trr_closed
theorem c2380t_closed : every (GhostNGram.checkLocal c2380M c2380S 2) c2380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c2380tl c2380tr (by decide +kernel) c2380tl_closed c2380tr_closed
noncomputable def c2380 : VerifiedNonhalting4 := ⟨c2380M,
  GhostNGram.check_neverHalts c2380M c2380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2380t_closed)⟩
noncomputable def c2381M : Machine 4 := unpackMachine4 713413397
noncomputable def c2381tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc7003d300c400f10cfc40ff00ffc0f0f0000c0c0f00cfc00fcc
noncomputable def c2381tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff380f3330338f0ce0cf38cffdcc0c833fd303f4c3fd03ff4300e
noncomputable def c2381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c2381tl c2381tr
noncomputable def c2381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2381t⟩
theorem c2381tl_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381tl.values = true := by
  decide +kernel
theorem c2381tr_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381tr.values = true := by
  decide +kernel
theorem c2381t_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c2381tl c2381tr (by decide +kernel) c2381tl_closed c2381tr_closed
noncomputable def c2381 : VerifiedNonhalting4 := ⟨c2381M,
  GhostNGram.check_neverHalts c2381M c2381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2381t_closed)⟩
noncomputable def c2382M : Machine 4 := unpackMachine4 777413397
noncomputable def c2382tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00f7c03d003c433f10ffc4fff003f30f0f0000c0c0f03cfc0c031
noncomputable def c2382tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffce03cccc0ce3c338f3ce0fff73032f0ff433fdf3ff4300e
noncomputable def c2382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c2382tl c2382tr
noncomputable def c2382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2382t⟩
theorem c2382tl_closed : every (GhostNGram.checkLocal c2382M c2382S 2) c2382tl.values = true := by
  decide +kernel
theorem c2382tr_closed : every (GhostNGram.checkLocal c2382M c2382S 2) c2382tr.values = true := by
  decide +kernel
theorem c2382t_closed : every (GhostNGram.checkLocal c2382M c2382S 2) c2382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c2382tl c2382tr (by decide +kernel) c2382tl_closed c2382tr_closed
noncomputable def c2382 : VerifiedNonhalting4 := ⟨c2382M,
  GhostNGram.check_neverHalts c2382M c2382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2382t_closed)⟩
noncomputable def c2383M : Machine 4 := unpackMachine4 841413397
noncomputable def c2383tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00f4c0fd03fc400f10cfc7003d03f300ff00ffc0f0f0000c0c0f00cfc0c031
noncomputable def c2383tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff380f330cf38c0ce3c3380fce0ffcb30320cfc80ffd30ff433fd33ff4300e
noncomputable def c2383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2383tl c2383tr
noncomputable def c2383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2383t⟩
theorem c2383tl_closed : every (GhostNGram.checkLocal c2383M c2383S 2) c2383tl.values = true := by
  decide +kernel
theorem c2383tr_closed : every (GhostNGram.checkLocal c2383M c2383S 2) c2383tr.values = true := by
  decide +kernel
theorem c2383t_closed : every (GhostNGram.checkLocal c2383M c2383S 2) c2383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2383tl c2383tr (by decide +kernel) c2383tl_closed c2383tr_closed
noncomputable def c2383 : VerifiedNonhalting4 := ⟨c2383M,
  GhostNGram.check_neverHalts c2383M c2383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2383t_closed)⟩
noncomputable def c2384M : Machine 4 := unpackMachine4 1033413397
noncomputable def c2384tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff00f3c0fcf00cfc0f0f0000c0c0f00c3c00cf0
noncomputable def c2384tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03d03fc7003d300f403f103f30c031003c433f1
noncomputable def c2384tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c2384tll c2384tlr
noncomputable def c2384trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330320cff40ffd33ff403fdf3cf4c0fd333f4c3fd
noncomputable def c2384trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc33ce0ff383cce3033830ce3c338fcce
noncomputable def c2384tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2384trl c2384trr
noncomputable def c2384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c2384tl c2384tr
noncomputable def c2384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c2384t⟩
theorem c2384tll_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384tll.values = true := by
  decide +kernel
theorem c2384tlr_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384tlr.values = true := by
  decide +kernel
theorem c2384tl_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c2384tll c2384tlr (by decide +kernel) c2384tll_closed c2384tlr_closed
theorem c2384trl_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384trl.values = true := by
  decide +kernel
theorem c2384trr_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384trr.values = true := by
  decide +kernel
theorem c2384tr_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2384trl c2384trr (by decide +kernel) c2384trl_closed c2384trr_closed
theorem c2384t_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c2384tl c2384tr (by decide +kernel) c2384tl_closed c2384tr_closed
noncomputable def c2384 : VerifiedNonhalting4 := ⟨c2384M,
  GhostNGram.check_neverHalts c2384M c2384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2384t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c2385M : Machine 4 := unpackMachine4 1097413397
noncomputable def c2385tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff00ffc033f03f3c003f0ccfc0f0f00f3c030f0000c0c0f0cc3c33cf0
noncomputable def c2385tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00f4c03dccfc40ff133fc40cf130fc4c03103f30cfcc003c433f1
noncomputable def c2385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c2385tll c2385tlr
noncomputable def c2385trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330320c0380ffd0cff733fd33ff4ccfd00ff4c0fd33cf7cf3d033f4c3fd
noncomputable def c2385trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccf3f330ff3b3fce03cccfcce0cf38f0ce3033b30cecf33b33ce
noncomputable def c2385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c2385trl c2385trr
noncomputable def c2385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c2385tl c2385tr
noncomputable def c2385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 5 3 2 0xfcc3300), c2385t⟩
theorem c2385tll_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tll.values = true := by
  decide +kernel
theorem c2385tlr_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tlr.values = true := by
  decide +kernel
theorem c2385tl_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c2385tll c2385tlr (by decide +kernel) c2385tll_closed c2385tlr_closed
theorem c2385trl_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385trl.values = true := by
  decide +kernel
theorem c2385trr_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385trr.values = true := by
  decide +kernel
theorem c2385tr_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c2385trl c2385trr (by decide +kernel) c2385trl_closed c2385trr_closed
theorem c2385t_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c2385tl c2385tr (by decide +kernel) c2385tl_closed c2385tr_closed
noncomputable def c2385 : VerifiedNonhalting4 := ⟨c2385M,
  GhostNGram.check_neverHalts c2385M c2385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2385t_closed)⟩
noncomputable def c2386M : Machine 4 := unpackMachine4 1161413397
noncomputable def c2386tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00f400f10cfc7003d3f3c00fcc000c0c0f03c3c0c031
noncomputable def c2386tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cccc0ce3c338fcce00fc80ff20cff73032033c8300e
noncomputable def c2386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249661) c2386tl c2386tr
noncomputable def c2386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c2386t⟩
theorem c2386tl_closed : every (GhostNGram.checkLocal c2386M c2386S 2) c2386tl.values = true := by
  decide +kernel
theorem c2386tr_closed : every (GhostNGram.checkLocal c2386M c2386S 2) c2386tr.values = true := by
  decide +kernel
theorem c2386t_closed : every (GhostNGram.checkLocal c2386M c2386S 2) c2386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249661) c2386tl c2386tr (by decide +kernel) c2386tl_closed c2386tr_closed
noncomputable def c2386 : VerifiedNonhalting4 := ⟨c2386M,
  GhostNGram.check_neverHalts c2386M c2386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2386t_closed)⟩
noncomputable def c2387M : Machine 4 := unpackMachine4 1225413397
noncomputable def c2387tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00f400f10cfc7003d3f3c00fcc000c0c0f03c3c0c031
noncomputable def c2387tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc0f33033cc03f330338f0ce0cff730320c038fcce
noncomputable def c2387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249661) c2387tl c2387tr
noncomputable def c2387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c2387t⟩
theorem c2387tl_closed : every (GhostNGram.checkLocal c2387M c2387S 2) c2387tl.values = true := by
  decide +kernel
theorem c2387tr_closed : every (GhostNGram.checkLocal c2387M c2387S 2) c2387tr.values = true := by
  decide +kernel
theorem c2387t_closed : every (GhostNGram.checkLocal c2387M c2387S 2) c2387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249661) c2387tl c2387tr (by decide +kernel) c2387tl_closed c2387tr_closed
noncomputable def c2387 : VerifiedNonhalting4 := ⟨c2387M,
  GhostNGram.check_neverHalts c2387M c2387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2387t_closed)⟩
noncomputable def c2388M : Machine 4 := unpackMachine4 1289413497
noncomputable def c2388tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ff0c0fcf03f00ffcf03c0f0f0000c0c030303c3f0f0
noncomputable def c2388tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc400f10c3c730f1ffff0c0310fff33ffc3fff3c031
noncomputable def c2388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249852) c2388tll c2388tlr
noncomputable def c2388trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc038f3fdfcff73032f00f433fd3cfc7f3f1c00f733fd
noncomputable def c2388trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cf0cf3f33cf3cf3ff0ce3033bc0ce3c33b300f
noncomputable def c2388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c2388trl c2388trr
noncomputable def c2388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c2388tl c2388tr
noncomputable def c2388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2388t⟩
theorem c2388tll_closed : every (GhostNGram.checkLocal c2388M c2388S 2) c2388tll.values = true := by
  decide +kernel
theorem c2388tlr_closed : every (GhostNGram.checkLocal c2388M c2388S 2) c2388tlr.values = true := by
  decide +kernel
theorem c2388tl_closed : every (GhostNGram.checkLocal c2388M c2388S 2) c2388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249852) c2388tll c2388tlr (by decide +kernel) c2388tll_closed c2388tlr_closed
theorem c2388trl_closed : every (GhostNGram.checkLocal c2388M c2388S 2) c2388trl.values = true := by
  decide +kernel
theorem c2388trr_closed : every (GhostNGram.checkLocal c2388M c2388S 2) c2388trr.values = true := by
  decide +kernel
theorem c2388tr_closed : every (GhostNGram.checkLocal c2388M c2388S 2) c2388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c2388trl c2388trr (by decide +kernel) c2388trl_closed c2388trr_closed
theorem c2388t_closed : every (GhostNGram.checkLocal c2388M c2388S 2) c2388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c2388tl c2388tr (by decide +kernel) c2388tl_closed c2388tr_closed
noncomputable def c2388 : VerifiedNonhalting4 := ⟨c2388M,
  GhostNGram.check_neverHalts c2388M c2388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2388t_closed)⟩
noncomputable def c2389M : Machine 4 := unpackMachine4 73413597
noncomputable def c2389t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0cc0ce3c33b3032f00f433fd0c03833f1300c400f100ff00030303c0f0f003ff3003d
noncomputable def c2389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2389t⟩
theorem c2389t_closed : every (GhostNGram.checkLocal c2389M c2389S 2) c2389t.values = true := by
  decide +kernel
noncomputable def c2389 : VerifiedNonhalting4 := ⟨c2389M,
  GhostNGram.check_neverHalts c2389M c2389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2389t_closed)⟩
noncomputable def c2390M : Machine 4 := unpackMachine4 137413597
noncomputable def c2390tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3003df00f433f1300c400f103fc40ff00ffc0f0f0000c0c0f00cfc00ffc
noncomputable def c2390tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff380fc330338f0ce0cf38cffdcc0c833fd00ff4c3fd03ff4300e
noncomputable def c2390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2390tl c2390tr
noncomputable def c2390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2390t⟩
theorem c2390tl_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tl.values = true := by
  decide +kernel
theorem c2390tr_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tr.values = true := by
  decide +kernel
theorem c2390t_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2390tl c2390tr (by decide +kernel) c2390tl_closed c2390tr_closed
noncomputable def c2390 : VerifiedNonhalting4 := ⟨c2390M,
  GhostNGram.check_neverHalts c2390M c2390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2390t_closed)⟩
noncomputable def c2391M : Machine 4 := unpackMachine4 201413597
noncomputable def c2391tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfdc00f7c03d0cfc4c031003c40ff10ffc033f003fc0f0f0000c0c0f000fc00ffc
noncomputable def c2391tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff380fc30cf38f0ce00f380fce0c038cffdcc0c833fd00ff4c3fd03ff4c0ce
noncomputable def c2391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2391tl c2391tr
noncomputable def c2391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2391t⟩
theorem c2391tl_closed : every (GhostNGram.checkLocal c2391M c2391S 2) c2391tl.values = true := by
  decide +kernel
theorem c2391tr_closed : every (GhostNGram.checkLocal c2391M c2391S 2) c2391tr.values = true := by
  decide +kernel
theorem c2391t_closed : every (GhostNGram.checkLocal c2391M c2391S 2) c2391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2391tl c2391tr (by decide +kernel) c2391tl_closed c2391tr_closed
noncomputable def c2391 : VerifiedNonhalting4 := ⟨c2391M,
  GhostNGram.check_neverHalts c2391M c2391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2391t_closed)⟩
noncomputable def c2392M : Machine 4 := unpackMachine4 393413597
noncomputable def c2392tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c330f03c3c0c0f0000c0033003cc030f0
noncomputable def c2392tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf33ff000cf00ff03f3c033f0ccfc03ff0
noncomputable def c2392tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c2392tlll c2392tllr
noncomputable def c2392tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00f7003d300f40ff10cfc733f133fc4ccf1303c40cf1300c4cf3c03ff0cffc003c4c3f1
noncomputable def c2392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3900) c2392tll c2392tlr
noncomputable def c2392trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc3b300e0cc3b303203ff4cffd0c03833fd00ff4c3fd303f7c33d33cf7cf3d333f733fd
noncomputable def c2392trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff0c0fc30ff0c3cc3cff380cc3cf30f33ce3f33833ce3c33b3f0e3033b30cecf3383fce
noncomputable def c2392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c2392trl c2392trr
noncomputable def c2392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c2392tl c2392tr
noncomputable def c2392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 5 3 2 0xfcc3300), c2392t⟩
theorem c2392tlll_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392tlll.values = true := by
  decide +kernel
theorem c2392tllr_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392tllr.values = true := by
  decide +kernel
theorem c2392tll_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c2392tlll c2392tllr (by decide +kernel) c2392tlll_closed c2392tllr_closed
theorem c2392tlr_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392tlr.values = true := by
  decide +kernel
theorem c2392tl_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3900) c2392tll c2392tlr (by decide +kernel) c2392tll_closed c2392tlr_closed
theorem c2392trl_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392trl.values = true := by
  decide +kernel
theorem c2392trr_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392trr.values = true := by
  decide +kernel
theorem c2392tr_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c2392trl c2392trr (by decide +kernel) c2392trl_closed c2392trr_closed
theorem c2392t_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c2392tl c2392tr (by decide +kernel) c2392tl_closed c2392tr_closed
noncomputable def c2392 : VerifiedNonhalting4 := ⟨c2392M,
  GhostNGram.check_neverHalts c2392M c2392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2392t_closed)⟩
noncomputable def c2393M : Machine 4 := unpackMachine4 457413597
noncomputable def c2393tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0fdc00f7c03d0cfc40f31003c40ff103ff00ff00ffc0f0f0000c0c0f00cfc0c031
noncomputable def c2393tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff380fc30cf38c0ce3c3380fce0ffcb30320cfc80ffd30ff433fd33ff4300e
noncomputable def c2393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2393tl c2393tr
noncomputable def c2393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2393t⟩
theorem c2393tl_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393tl.values = true := by
  decide +kernel
theorem c2393tr_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393tr.values = true := by
  decide +kernel
theorem c2393t_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2393tl c2393tr (by decide +kernel) c2393tl_closed c2393tr_closed
noncomputable def c2393 : VerifiedNonhalting4 := ⟨c2393M,
  GhostNGram.check_neverHalts c2393M c2393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2393t_closed)⟩
noncomputable def c2394M : Machine 4 := unpackMachine4 521413597
noncomputable def c2394tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03df3cf400f10cfc7003d3f3c00ffc000c0c0f03c3c0c031
noncomputable def c2394tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0cc0ce3c338fcce00fc80ff2cc0c80f32033c8300e
noncomputable def c2394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c2394tl c2394tr
noncomputable def c2394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c2394t⟩
theorem c2394tl_closed : every (GhostNGram.checkLocal c2394M c2394S 2) c2394tl.values = true := by
  decide +kernel
theorem c2394tr_closed : every (GhostNGram.checkLocal c2394M c2394S 2) c2394tr.values = true := by
  decide +kernel
theorem c2394t_closed : every (GhostNGram.checkLocal c2394M c2394S 2) c2394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c2394tl c2394tr (by decide +kernel) c2394tl_closed c2394tr_closed
noncomputable def c2394 : VerifiedNonhalting4 := ⟨c2394M,
  GhostNGram.check_neverHalts c2394M c2394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2394t_closed)⟩
noncomputable def c2395M : Machine 4 := unpackMachine4 585413597
noncomputable def c2395tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031330c4cff03ffc00ffc333c0fcf0000c0c0f03c3c0f3f0
noncomputable def c2395tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fdf33f7cc3dc3cf7cf3dc00f7c03d003c433f10ffc70c3d
noncomputable def c2395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c2395tll c2395tlr
noncomputable def c2395trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff20c03b3c32cfccb33f2f3ff43ffdf0ff433fdc3ff73032
noncomputable def c2395trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0303f0cffce0000c0c033f338f3ce30338f0ce33338cfce
noncomputable def c2395tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c2395trl c2395trr
noncomputable def c2395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c2395tl c2395tr
noncomputable def c2395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 4 3 2 0x3c3300), c2395t⟩
theorem c2395tll_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395tll.values = true := by
  decide +kernel
theorem c2395tlr_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395tlr.values = true := by
  decide +kernel
theorem c2395tl_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c2395tll c2395tlr (by decide +kernel) c2395tll_closed c2395tlr_closed
theorem c2395trl_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395trl.values = true := by
  decide +kernel
theorem c2395trr_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395trr.values = true := by
  decide +kernel
theorem c2395tr_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c2395trl c2395trr (by decide +kernel) c2395trl_closed c2395trr_closed
theorem c2395t_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c2395tl c2395tr (by decide +kernel) c2395tl_closed c2395tr_closed
noncomputable def c2395 : VerifiedNonhalting4 := ⟨c2395M,
  GhostNGram.check_neverHalts c2395M c2395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2395t_closed)⟩
noncomputable def c2396M : Machine 4 := unpackMachine4 777413597
noncomputable def c2396t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fccc0ce3c33b30320cff43ffd0c03b003d003c433f103ff00030303c0f0f0300c7c03d
noncomputable def c2396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2396t⟩
theorem c2396t_closed : every (GhostNGram.checkLocal c2396M c2396S 2) c2396t.values = true := by
  decide +kernel
noncomputable def c2396 : VerifiedNonhalting4 := ⟨c2396M,
  GhostNGram.check_neverHalts c2396M c2396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2396t_closed)⟩
noncomputable def c2397M : Machine 4 := unpackMachine4 841413597
noncomputable def c2397tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc7003d300c400f10cfc40ff00ffc0f0f0000c0c0f00cfc00ffc
noncomputable def c2397tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff380ff330338f0ce0cf38cffdcc0c833fd303f4c3fd03ff4300e
noncomputable def c2397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c2397tl c2397tr
noncomputable def c2397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2397t⟩
theorem c2397tl_closed : every (GhostNGram.checkLocal c2397M c2397S 2) c2397tl.values = true := by
  decide +kernel
theorem c2397tr_closed : every (GhostNGram.checkLocal c2397M c2397S 2) c2397tr.values = true := by
  decide +kernel
theorem c2397t_closed : every (GhostNGram.checkLocal c2397M c2397S 2) c2397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c2397tl c2397tr (by decide +kernel) c2397tl_closed c2397tr_closed
noncomputable def c2397 : VerifiedNonhalting4 := ⟨c2397M,
  GhostNGram.check_neverHalts c2397M c2397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2397t_closed)⟩
noncomputable def c2398M : Machine 4 := unpackMachine4 1033413597
noncomputable def c2398tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc7003d300c400f10cfc40ff00ffc0f0f0000c0c0f00cfc00ffc
noncomputable def c2398tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff380ff330338f0ce0cf38cffdcc0c833fd303f4c3fd03ff4300e
noncomputable def c2398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c2398tl c2398tr
noncomputable def c2398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2398t⟩
theorem c2398tl_closed : every (GhostNGram.checkLocal c2398M c2398S 2) c2398tl.values = true := by
  decide +kernel
theorem c2398tr_closed : every (GhostNGram.checkLocal c2398M c2398S 2) c2398tr.values = true := by
  decide +kernel
theorem c2398t_closed : every (GhostNGram.checkLocal c2398M c2398S 2) c2398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c2398tl c2398tr (by decide +kernel) c2398tl_closed c2398tr_closed
noncomputable def c2398 : VerifiedNonhalting4 := ⟨c2398M,
  GhostNGram.check_neverHalts c2398M c2398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2398t_closed)⟩
noncomputable def c2399M : Machine 4 := unpackMachine4 1097413597
noncomputable def c2399tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc7003d300c400f10cfc40ff00ffc0f0f0000c0c0f00cfc00ffc
noncomputable def c2399tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff380ff330338f0ce0cf38cffdcc0c833fd303f4c3fd03ff4300e
noncomputable def c2399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c2399tl c2399tr
noncomputable def c2399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2399t⟩
theorem c2399tl_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399tl.values = true := by
  decide +kernel
theorem c2399tr_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399tr.values = true := by
  decide +kernel
theorem c2399t_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c2399tl c2399tr (by decide +kernel) c2399tl_closed c2399tr_closed
noncomputable def c2399 : VerifiedNonhalting4 := ⟨c2399M,
  GhostNGram.check_neverHalts c2399M c2399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2399t_closed)⟩
noncomputable def c2400M : Machine 4 := unpackMachine4 1161413597
noncomputable def c2400t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fccc0ce3c3380ff20cff730320c03b003d003c433f103ff00030303c0f0f0300c7c03d
noncomputable def c2400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2400t⟩
theorem c2400t_closed : every (GhostNGram.checkLocal c2400M c2400S 2) c2400t.values = true := by
  decide +kernel
noncomputable def c2400 : VerifiedNonhalting4 := ⟨c2400M,
  GhostNGram.check_neverHalts c2400M c2400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2400t_closed)⟩
noncomputable def c2401M : Machine 4 := unpackMachine4 1225413597
noncomputable def c2401t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff330338f0cecc0cbc03d0cff4300e0cfc4c031003c4f0f0000c0c0f003ff3003d
noncomputable def c2401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2401t⟩
theorem c2401t_closed : every (GhostNGram.checkLocal c2401M c2401S 2) c2401t.values = true := by
  decide +kernel
noncomputable def c2401 : VerifiedNonhalting4 := ⟨c2401M,
  GhostNGram.check_neverHalts c2401M c2401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2401t_closed)⟩
noncomputable def c2402M : Machine 4 := unpackMachine4 73437337
noncomputable def c2402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f0ce030fc0e30c8c0e033bcf1c3c4cf1c0c4030c0c000c03c403d
noncomputable def c2402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2402t⟩
theorem c2402t_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402t.values = true := by
  decide +kernel
noncomputable def c2402 : VerifiedNonhalting4 := ⟨c2402M,
  GhostNGram.check_neverHalts c2402M c2402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2402t_closed)⟩
noncomputable def c2403M : Machine 4 := unpackMachine4 7945437217
noncomputable def c2403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c3c30c0ce303bc0ec33803d33c7cf103c4030c0c3031c3c4c32
noncomputable def c2403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2403t⟩
theorem c2403t_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403t.values = true := by
  decide +kernel
noncomputable def c2403 : VerifiedNonhalting4 := ⟨c2403M,
  GhostNGram.check_neverHalts c2403M c2403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2403t_closed)⟩
noncomputable def c2404M : Machine 4 := unpackMachine4 20745437217
noncomputable def c2404tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c43ff0300c433f0000c0c0f03c3c00ff0
noncomputable def c2404tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ff433fd03ff4c0fd03fc7003df00f4c3fd
noncomputable def c2404tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c2404tll c2404tlr
noncomputable def c2404trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0cc0c33c30c33ce0c038c0ce3c3383fce
noncomputable def c2404trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc3ff03ffcc0ff0ff0f003ff00fc03ff
noncomputable def c2404tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4035) c2404trl c2404trr
noncomputable def c2404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2404tl c2404tr
noncomputable def c2404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2404t⟩
theorem c2404tll_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404tll.values = true := by
  decide +kernel
theorem c2404tlr_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404tlr.values = true := by
  decide +kernel
theorem c2404tl_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c2404tll c2404tlr (by decide +kernel) c2404tll_closed c2404tlr_closed
theorem c2404trl_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404trl.values = true := by
  decide +kernel
theorem c2404trr_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404trr.values = true := by
  decide +kernel
theorem c2404tr_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4035) c2404trl c2404trr (by decide +kernel) c2404trl_closed c2404trr_closed
theorem c2404t_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2404tl c2404tr (by decide +kernel) c2404tl_closed c2404tr_closed
noncomputable def c2404 : VerifiedNonhalting4 := ⟨c2404M,
  GhostNGram.check_neverHalts c2404M c2404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2404t_closed)⟩
noncomputable def c2405M : Machine 4 := unpackMachine4 393437237
noncomputable def c2405tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc30c03c3303f0c33c003f000c3000f0c03c33330000c0333003cc00cf0
noncomputable def c2405tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300f4c33d03fc4cff1c00f4ccf100fc4c0f1300c400f1033c4c3f1
noncomputable def c2405tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53004) c2405tll c2405tlr
noncomputable def c2405trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033830ceccc383f0ecfc38300ecc038ccfd303f40cfdcc0c8330e
noncomputable def c2405trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0f33c30f30f3cc300f0cc0c30c30c33ce0f33b3cceccf3b30c3
noncomputable def c2405tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c2405trl c2405trr
noncomputable def c2405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c2405tl c2405tr
noncomputable def c2405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2405t⟩
theorem c2405tll_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405tll.values = true := by
  decide +kernel
theorem c2405tlr_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405tlr.values = true := by
  decide +kernel
theorem c2405tl_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53004) c2405tll c2405tlr (by decide +kernel) c2405tll_closed c2405tlr_closed
theorem c2405trl_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405trl.values = true := by
  decide +kernel
theorem c2405trr_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405trr.values = true := by
  decide +kernel
theorem c2405tr_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c2405trl c2405trr (by decide +kernel) c2405trl_closed c2405trr_closed
theorem c2405t_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c2405tl c2405tr (by decide +kernel) c2405tl_closed c2405tr_closed
noncomputable def c2405 : VerifiedNonhalting4 := ⟨c2405M,
  GhostNGram.check_neverHalts c2405M c2405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2405t_closed)⟩
noncomputable def c2406M : Machine 4 := unpackMachine4 393437257
noncomputable def c2406tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x739ced663a774000ac000002812b1ced663a774739cebe97a7740158ed663a774639ced663a774000acbe97a7742b1cebe97a77400005002facb0000000000018000000d66281807769d002facd0639cebe97a774
noncomputable def c2406tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x739ce05f4bee92b1cebeb31ee973bb4002fa5e50158e05f4bee9639ce05f4bee9a769200000b9d000acbeb31ea10000005f59895000000000328100000cc5032810159200000b9d2b3b4002fa5e5
noncomputable def c2406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4173419721523841) c2406tll c2406tlr
noncomputable def c2406trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x2b1dd002faa2e739dd002faa2e000ac00007916000050000060e00005d662860eed3b40000791673bb405f598f5015850000038273bb400017ee9739cebeb31ee963bb400017ee963bb405f598f5a768500000382
noncomputable def c2406trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x639ddbeb31d53739ddbeb31d53639dd05f4bd53739dd05f4bd532b1ddbeb31d53000ac00017d4bed3b400017d4b7769d00000a5e639dd05f59a46739dd05f59a4600000beb314030159d05f4bd53
noncomputable def c2406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23764154030662) c2406trl c2406trr
noncomputable def c2406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1752409985720041) c2406tl c2406tr
noncomputable def c2406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0x2fa05f5900017beb3105f4bd662800000), (unpackWindows 15 4 5 0x7769d739dd639dd2b1dd0159ded3b473bb463bb4739ce639ce2b1ce0158e000ac0000500000), c2406t⟩
theorem c2406tll_closed : every (GhostNGram.checkLocal c2406M c2406S 3) c2406tll.values = true := by
  decide +kernel
theorem c2406tlr_closed : every (GhostNGram.checkLocal c2406M c2406S 3) c2406tlr.values = true := by
  decide +kernel
theorem c2406tl_closed : every (GhostNGram.checkLocal c2406M c2406S 3) c2406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4173419721523841) c2406tll c2406tlr (by decide +kernel) c2406tll_closed c2406tlr_closed
theorem c2406trl_closed : every (GhostNGram.checkLocal c2406M c2406S 3) c2406trl.values = true := by
  decide +kernel
theorem c2406trr_closed : every (GhostNGram.checkLocal c2406M c2406S 3) c2406trr.values = true := by
  decide +kernel
theorem c2406tr_closed : every (GhostNGram.checkLocal c2406M c2406S 3) c2406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23764154030662) c2406trl c2406trr (by decide +kernel) c2406trl_closed c2406trr_closed
theorem c2406t_closed : every (GhostNGram.checkLocal c2406M c2406S 3) c2406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1752409985720041) c2406tl c2406tr (by decide +kernel) c2406tl_closed c2406tr_closed
noncomputable def c2406 : VerifiedNonhalting4 := ⟨c2406M,
  GhostNGram.check_neverHalts c2406M c2406S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2406t_closed)⟩
noncomputable def c2407M : Machine 4 := unpackMachine4 393437277
noncomputable def c2407tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c333f3000c300f30000c03330cccc03f30
noncomputable def c2407tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc4ccf130fc4c0f133c30c031003c40cf1
noncomputable def c2407tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3852) c2407tlll c2407tllr
noncomputable def c2407tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c800f2c03c8cffd03ff70ffdcc0cb03fd333f403fd303f4c03d30cf4cf3d033f4c3fd
noncomputable def c2407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c2407tll c2407tlr
noncomputable def c2407trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc33b3f0e3033b330ecc038330e0fc3b3ff233fc83ff203fc803f2c0fc8c3f2c3fc8300e
noncomputable def c2407trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff0ccfc30ff0f33c300f0c33c303f0c3cc30c30f30c3cff3b33ce03f38cfce3030f3cc3
noncomputable def c2407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c2407trl c2407trr
noncomputable def c2407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199922) c2407tl c2407tr
noncomputable def c2407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2407t⟩
theorem c2407tlll_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tlll.values = true := by
  decide +kernel
theorem c2407tllr_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tllr.values = true := by
  decide +kernel
theorem c2407tll_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3852) c2407tlll c2407tllr (by decide +kernel) c2407tlll_closed c2407tllr_closed
theorem c2407tlr_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tlr.values = true := by
  decide +kernel
theorem c2407tl_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c2407tll c2407tlr (by decide +kernel) c2407tll_closed c2407tlr_closed
theorem c2407trl_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407trl.values = true := by
  decide +kernel
theorem c2407trr_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407trr.values = true := by
  decide +kernel
theorem c2407tr_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c2407trl c2407trr (by decide +kernel) c2407trl_closed c2407trr_closed
theorem c2407t_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199922) c2407tl c2407tr (by decide +kernel) c2407tl_closed c2407tr_closed
noncomputable def c2407 : VerifiedNonhalting4 := ⟨c2407M,
  GhostNGram.check_neverHalts c2407M c2407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2407t_closed)⟩
noncomputable def c2408M : Machine 4 := unpackMachine4 393437297
noncomputable def c2408tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x575d31e6d388f4015d74c65e2e23d01d75d31978b88f4000574c79b4e23d00000531978b88f400000000000000c00000001e6d32030000000500065e6cc0015d31978b88f40
noncomputable def c2408tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x75d74c79b4de4210015d31e6d37908415d74c79b4de4210575d31978b790843215a100065e6d60000531978b7908400574c65e2de4211d75d31978b79084
noncomputable def c2408tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2122834927009959744) c2408tlll c2408tllr
noncomputable def c2408tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x575e2e23dd315a15940000006474000531979b4e12100000578b88f74c4000000065e6d315856856000000140400000000000c5010000006d32031404014c5000000191d
noncomputable def c2408tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x74c85600065e2db5d75d75b4e23dd3114c85600065e2db4015d75b4e23dd3115d75d78b88f74c5d75d75e2e23dd3100015d6d388f74c4575d75b4e23dd31
noncomputable def c2408tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 6147774011923761) c2408tlrl c2408tlrr
noncomputable def c2408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 91259465106689) c2408tll c2408tlr
noncomputable def c2408trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x14000000c0e75d74c65e6d38624014c140000007025a15850000001c09d75d30065e2e18974c85601979b4e14015d30065e2e18915d74c01978b8624575d31979b4e189
noncomputable def c2408trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x75d75d65e2e230f8015d75978b88c3e15d75d65e2e230f9d74c8400197962e00014c000007505a15a15800001d41615d32100065e58b8000575978b88c3e
noncomputable def c2408trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1505070550030) c2408trll c2408trlr
noncomputable def c2408trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x14c84065e2de5b00000065e6d3200c000530000065e53856856000019794dd74c84065e6d64e15d75d79b4e230f9d75d75e6d388c3e00532101979b5938c85684000001666
noncomputable def c2408trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x75d31065e6d389edd74c40065e2e27b15d31065e6d389ec014c40065e2e27b75d32101978b796c574c85979b4de5b75d32165e6d3796c574c40065e2e27b
noncomputable def c2408trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 393159246400904795) c2408trrl c2408trrr
noncomputable def c2408tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 6147775070243902) c2408trl c2408trr
noncomputable def c2408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2103767615435858297) c2408tl c2408tr
noncomputable def c2408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 6 0x79b4e265e2e200065e01979b00001965e6d301978b79b4c8000000), (unpackWindows 16 4 6 0x3215a175d32115d32100532175d75d15d75d00575d00015d85685674c85675d74c15d74c00574c00014c000005000000), c2408t⟩
theorem c2408tlll_closed : every (GhostNGram.checkLocal c2408M c2408S 3) c2408tlll.values = true := by
  decide +kernel
theorem c2408tllr_closed : every (GhostNGram.checkLocal c2408M c2408S 3) c2408tllr.values = true := by
  decide +kernel
theorem c2408tll_closed : every (GhostNGram.checkLocal c2408M c2408S 3) c2408tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2122834927009959744) c2408tlll c2408tllr (by decide +kernel) c2408tlll_closed c2408tllr_closed
theorem c2408tlrl_closed : every (GhostNGram.checkLocal c2408M c2408S 3) c2408tlrl.values = true := by
  decide +kernel
theorem c2408tlrr_closed : every (GhostNGram.checkLocal c2408M c2408S 3) c2408tlrr.values = true := by
  decide +kernel
theorem c2408tlr_closed : every (GhostNGram.checkLocal c2408M c2408S 3) c2408tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 6147774011923761) c2408tlrl c2408tlrr (by decide +kernel) c2408tlrl_closed c2408tlrr_closed
theorem c2408tl_closed : every (GhostNGram.checkLocal c2408M c2408S 3) c2408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 91259465106689) c2408tll c2408tlr (by decide +kernel) c2408tll_closed c2408tlr_closed
theorem c2408trll_closed : every (GhostNGram.checkLocal c2408M c2408S 3) c2408trll.values = true := by
  decide +kernel
theorem c2408trlr_closed : every (GhostNGram.checkLocal c2408M c2408S 3) c2408trlr.values = true := by
  decide +kernel
theorem c2408trl_closed : every (GhostNGram.checkLocal c2408M c2408S 3) c2408trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1505070550030) c2408trll c2408trlr (by decide +kernel) c2408trll_closed c2408trlr_closed
theorem c2408trrl_closed : every (GhostNGram.checkLocal c2408M c2408S 3) c2408trrl.values = true := by
  decide +kernel
theorem c2408trrr_closed : every (GhostNGram.checkLocal c2408M c2408S 3) c2408trrr.values = true := by
  decide +kernel
theorem c2408trr_closed : every (GhostNGram.checkLocal c2408M c2408S 3) c2408trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 393159246400904795) c2408trrl c2408trrr (by decide +kernel) c2408trrl_closed c2408trrr_closed
theorem c2408tr_closed : every (GhostNGram.checkLocal c2408M c2408S 3) c2408tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 6147775070243902) c2408trl c2408trr (by decide +kernel) c2408trl_closed c2408trr_closed
theorem c2408t_closed : every (GhostNGram.checkLocal c2408M c2408S 3) c2408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2103767615435858297) c2408tl c2408tr (by decide +kernel) c2408tl_closed c2408tr_closed
noncomputable def c2408 : VerifiedNonhalting4 := ⟨c2408M,
  GhostNGram.check_neverHalts c2408M c2408S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2408t_closed)⟩
noncomputable def c2409M : Machine 4 := unpackMachine4 393437337
noncomputable def c2409tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f30cccc00f300fcc33c30000c00c300f0c03330
noncomputable def c2409tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f130cc4cf31003c4c03130c300f0c33c30cc31
noncomputable def c2409tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c2409tlll c2409tllr
noncomputable def c2409tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33dc30f4cc3dc0cf7003d333c4c3f133fc4c03d
noncomputable def c2409tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fdc33f4ccfdc0ff4c0fd33cf400fdc03f40cfd
noncomputable def c2409tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200509) c2409tlrl c2409tlrr
noncomputable def c2409tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2409tll c2409tlr
noncomputable def c2409trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff2cc3cb3cf2ccfcb333233ff73032cf0cb3f32
noncomputable def c2409trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ce0fc3b3f0e30338330ecc0383c0ecf03b330e
noncomputable def c2409trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2409trll c2409trlr
noncomputable def c2409trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccc33030c30c3cc30ccfcecf338c3ceccf3b3fce
noncomputable def c2409trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff0ccfc30ff0c33c3cf30c03c330f0f33c3
noncomputable def c2409trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15555) c2409trrl c2409trrr
noncomputable def c2409tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c2409trl c2409trr
noncomputable def c2409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200701) c2409tl c2409tr
noncomputable def c2409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2409t⟩
theorem c2409tlll_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409tlll.values = true := by
  decide +kernel
theorem c2409tllr_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409tllr.values = true := by
  decide +kernel
theorem c2409tll_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c2409tlll c2409tllr (by decide +kernel) c2409tlll_closed c2409tllr_closed
theorem c2409tlrl_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409tlrl.values = true := by
  decide +kernel
theorem c2409tlrr_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409tlrr.values = true := by
  decide +kernel
theorem c2409tlr_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200509) c2409tlrl c2409tlrr (by decide +kernel) c2409tlrl_closed c2409tlrr_closed
theorem c2409tl_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2409tll c2409tlr (by decide +kernel) c2409tll_closed c2409tlr_closed
theorem c2409trll_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409trll.values = true := by
  decide +kernel
theorem c2409trlr_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409trlr.values = true := by
  decide +kernel
theorem c2409trl_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2409trll c2409trlr (by decide +kernel) c2409trll_closed c2409trlr_closed
theorem c2409trrl_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409trrl.values = true := by
  decide +kernel
theorem c2409trrr_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409trrr.values = true := by
  decide +kernel
theorem c2409trr_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15555) c2409trrl c2409trrr (by decide +kernel) c2409trrl_closed c2409trrr_closed
theorem c2409tr_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c2409trl c2409trr (by decide +kernel) c2409trl_closed c2409trr_closed
theorem c2409t_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200701) c2409tl c2409tr (by decide +kernel) c2409tl_closed c2409tr_closed
noncomputable def c2409 : VerifiedNonhalting4 := ⟨c2409M,
  GhostNGram.check_neverHalts c2409M c2409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2409t_closed)⟩
noncomputable def c2410M : Machine 4 := unpackMachine4 393437357
noncomputable def c2410tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c43c3103c30cf0c300c40f3000c303330000c00330cccc0c30c
noncomputable def c2410tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cf40cfd00cf4c33d03cf4c3f1c00f40cf1003c4c0f1333c4c03d
noncomputable def c2410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212017) c2410tll c2410tlr
noncomputable def c2410trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc38c0ce0cc3b330e0fc38ff320c038f332cc0c833320fccb300e
noncomputable def c2410trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0f33c30f30f3cc300f0c30c3cc30f3cce033383cce3030c0cc3
noncomputable def c2410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c2410trl c2410trr
noncomputable def c2410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c2410tl c2410tr
noncomputable def c2410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2410t⟩
theorem c2410tll_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410tll.values = true := by
  decide +kernel
theorem c2410tlr_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410tlr.values = true := by
  decide +kernel
theorem c2410tl_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212017) c2410tll c2410tlr (by decide +kernel) c2410tll_closed c2410tlr_closed
theorem c2410trl_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410trl.values = true := by
  decide +kernel
theorem c2410trr_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410trr.values = true := by
  decide +kernel
theorem c2410tr_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c2410trl c2410trr (by decide +kernel) c2410trl_closed c2410trr_closed
theorem c2410t_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c2410tl c2410tr (by decide +kernel) c2410tl_closed c2410tr_closed
noncomputable def c2410 : VerifiedNonhalting4 := ⟨c2410M,
  GhostNGram.check_neverHalts c2410M c2410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2410t_closed)⟩
noncomputable def c2411M : Machine 4 := unpackMachine4 393437377
noncomputable def c2411tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c333f3000c30c30ccccc00f30000c003300ccc03f30
noncomputable def c2411tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc40cf1333c4c3f133cc400f1300c4cc3130cc4c0f1
noncomputable def c2411tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53004) c2411tlll c2411tllr
noncomputable def c2411tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03f4c33dc3cf4cf3dc30f4cc3dc00f4c03d030f7033d
noncomputable def c2411tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc32c3ff4cffdcc0cb03fd033f70cfd333f4c3fd
noncomputable def c2411tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2411tlrl c2411tlrr
noncomputable def c2411tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c2411tll c2411tlr
noncomputable def c2411trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc803f2ccfc80ff2003cb30f2cf0cb3332cfccb3cf2
noncomputable def c2411trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ce0fc3b3f0e00338330ecc0383c0ecf03b330e
noncomputable def c2411trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2411trll c2411trlr
noncomputable def c2411trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc30c00c33030c30c3ccf38cfce3333b3cce30f3b3fce
noncomputable def c2411trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc3ccf0ccfc30ff0cc3c30f30f3cc300f0c33c3
noncomputable def c2411trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52419) c2411trrl c2411trrr
noncomputable def c2411tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c2411trl c2411trr
noncomputable def c2411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c2411tl c2411tr
noncomputable def c2411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2411t⟩
theorem c2411tlll_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tlll.values = true := by
  decide +kernel
theorem c2411tllr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tllr.values = true := by
  decide +kernel
theorem c2411tll_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53004) c2411tlll c2411tllr (by decide +kernel) c2411tlll_closed c2411tllr_closed
theorem c2411tlrl_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tlrl.values = true := by
  decide +kernel
theorem c2411tlrr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tlrr.values = true := by
  decide +kernel
theorem c2411tlr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2411tlrl c2411tlrr (by decide +kernel) c2411tlrl_closed c2411tlrr_closed
theorem c2411tl_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c2411tll c2411tlr (by decide +kernel) c2411tll_closed c2411tlr_closed
theorem c2411trll_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411trll.values = true := by
  decide +kernel
theorem c2411trlr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411trlr.values = true := by
  decide +kernel
theorem c2411trl_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2411trll c2411trlr (by decide +kernel) c2411trll_closed c2411trlr_closed
theorem c2411trrl_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411trrl.values = true := by
  decide +kernel
theorem c2411trrr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411trrr.values = true := by
  decide +kernel
theorem c2411trr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52419) c2411trrl c2411trrr (by decide +kernel) c2411trrl_closed c2411trrr_closed
theorem c2411tr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c2411trl c2411trr (by decide +kernel) c2411trl_closed c2411trr_closed
theorem c2411t_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c2411tl c2411tr (by decide +kernel) c2411tl_closed c2411tr_closed
noncomputable def c2411 : VerifiedNonhalting4 := ⟨c2411M,
  GhostNGram.check_neverHalts c2411M c2411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2411t_closed)⟩
noncomputable def c2412M : Machine 4 := unpackMachine4 393437397
noncomputable def c2412tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c30000c30030030c03cc03f30000c03330cccc33f30
noncomputable def c2412tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf1003c4c0f1033c4c33133c30c031330c4cf31
noncomputable def c2412tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3852) c2412tlll c2412tllr
noncomputable def c2412tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03f4c33dc3cf4cf3dc30f4cc3d33fc7003d300f7033d
noncomputable def c2412tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c32c3ff4cffdcc0cb03fd033f70cfd333f4c3fd
noncomputable def c2412tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2412tlrl c2412tlrr
noncomputable def c2412tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c2412tll c2412tlr
noncomputable def c2412trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3b300e0f03b3c0eccfcb3ff2cfccb30f2cf3c8300e
noncomputable def c2412trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcecf338c3ceccf3b30ce0fc3b3f0e30338ccce
noncomputable def c2412trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c2412trll c2412trlr
noncomputable def c2412trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c3cf00cc0c30c30c0c030000c3003cc00c3c03
noncomputable def c2412trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc3ccf0ccfc30ff0cc3c30f30f3cc300f0c33c3
noncomputable def c2412trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52419) c2412trrl c2412trrr
noncomputable def c2412tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c2412trl c2412trr
noncomputable def c2412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c2412tl c2412tr
noncomputable def c2412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2412t⟩
theorem c2412tlll_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tlll.values = true := by
  decide +kernel
theorem c2412tllr_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tllr.values = true := by
  decide +kernel
theorem c2412tll_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3852) c2412tlll c2412tllr (by decide +kernel) c2412tlll_closed c2412tllr_closed
theorem c2412tlrl_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tlrl.values = true := by
  decide +kernel
theorem c2412tlrr_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tlrr.values = true := by
  decide +kernel
theorem c2412tlr_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2412tlrl c2412tlrr (by decide +kernel) c2412tlrl_closed c2412tlrr_closed
theorem c2412tl_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c2412tll c2412tlr (by decide +kernel) c2412tll_closed c2412tlr_closed
theorem c2412trll_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412trll.values = true := by
  decide +kernel
theorem c2412trlr_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412trlr.values = true := by
  decide +kernel
theorem c2412trl_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c2412trll c2412trlr (by decide +kernel) c2412trll_closed c2412trlr_closed
theorem c2412trrl_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412trrl.values = true := by
  decide +kernel
theorem c2412trrr_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412trrr.values = true := by
  decide +kernel
theorem c2412trr_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52419) c2412trrl c2412trrr (by decide +kernel) c2412trrl_closed c2412trrr_closed
theorem c2412tr_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c2412trl c2412trr (by decide +kernel) c2412trl_closed c2412trr_closed
theorem c2412t_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c2412tl c2412tr (by decide +kernel) c2412tl_closed c2412tr_closed
noncomputable def c2412 : VerifiedNonhalting4 := ⟨c2412M,
  GhostNGram.check_neverHalts c2412M c2412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2412t_closed)⟩
noncomputable def c2413M : Machine 4 := unpackMachine4 393437437
noncomputable def c2413tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0c33c0ffc033f0ccfc33ff00f3c030f0cc3c33330000c0333003cc33cf0
noncomputable def c2413tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3d303f4c03d33fc7003d30cf40cf1333c400f133cf0c031303c4c3f1
noncomputable def c2413tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3900) c2413tll c2413tlr
noncomputable def c2413trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033b30ce0fc38330eccc3b3f0e0c038cffdcc0c8c3fd333f403fd03ff7300e
noncomputable def c2413trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc3cff0f33c300f0c33c303f0f30c30f30cc0c3ccf3b3fce0c30f3cc3
noncomputable def c2413tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c2413trl c2413trr
noncomputable def c2413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c2413tl c2413tr
noncomputable def c2413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2413t⟩
theorem c2413tll_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tll.values = true := by
  decide +kernel
theorem c2413tlr_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tlr.values = true := by
  decide +kernel
theorem c2413tl_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3900) c2413tll c2413tlr (by decide +kernel) c2413tll_closed c2413tlr_closed
theorem c2413trl_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413trl.values = true := by
  decide +kernel
theorem c2413trr_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413trr.values = true := by
  decide +kernel
theorem c2413tr_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c2413trl c2413trr (by decide +kernel) c2413trl_closed c2413trr_closed
theorem c2413t_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c2413tl c2413tr (by decide +kernel) c2413tl_closed c2413tr_closed
noncomputable def c2413 : VerifiedNonhalting4 := ⟨c2413M,
  GhostNGram.check_neverHalts c2413M c2413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2413t_closed)⟩
noncomputable def c2414M : Machine 4 := unpackMachine4 393437457
noncomputable def c2414tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x7bdefd663a7f4000ac000002812b1efd663a7f47bdefbe97a7f40158fd663a7f463defd663a7f4000acbe97a7f42b1efbe97a7f400005002facb0000000000018000000d66281807f69d002facd063defbe97a7f4
noncomputable def c2414tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x7bdef05f4bee92b1efbeb31ee97bfb4002fa5e50158f05f4bee963def05f4bee9a769200000b9d000acbeb31ea10000005f59895000000000328100000cc5032810159200000b9d2b3b4002fa5e5
noncomputable def c2414tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4173419721523841) c2414tll c2414tlr
noncomputable def c2414trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x2b1fd002faa2e7bdfd002faa2e000ac00007916000050000060e00005d662860eed3b4000079167bfb405f598f501585000003827bfb400017ee97bdefbeb31ee963fb400017ee963fb405f598f5a768500000382
noncomputable def c2414trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x63dfdbeb31d537bdfdbeb31d5363dfd05f4bd537bdfd05f4bd532b1fdbeb31d53000ac00017d4bed3b400017d4b7f69d00000a5e63dfd05f59a467bdfd05f59a4600000beb314030159d05f4bd53
noncomputable def c2414tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23764154030662) c2414trl c2414trr
noncomputable def c2414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1756949766151913) c2414tl c2414tr
noncomputable def c2414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0x2fa05f5900017beb3105f4bd662800000), (unpackWindows 15 4 5 0x7f69d7bdfd63dfd2b1fd0159ded3b47bfb463fb47bdef63def2b1ef0158f000ac0000500000), c2414t⟩
theorem c2414tll_closed : every (GhostNGram.checkLocal c2414M c2414S 3) c2414tll.values = true := by
  decide +kernel
theorem c2414tlr_closed : every (GhostNGram.checkLocal c2414M c2414S 3) c2414tlr.values = true := by
  decide +kernel
theorem c2414tl_closed : every (GhostNGram.checkLocal c2414M c2414S 3) c2414tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4173419721523841) c2414tll c2414tlr (by decide +kernel) c2414tll_closed c2414tlr_closed
theorem c2414trl_closed : every (GhostNGram.checkLocal c2414M c2414S 3) c2414trl.values = true := by
  decide +kernel
theorem c2414trr_closed : every (GhostNGram.checkLocal c2414M c2414S 3) c2414trr.values = true := by
  decide +kernel
theorem c2414tr_closed : every (GhostNGram.checkLocal c2414M c2414S 3) c2414tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23764154030662) c2414trl c2414trr (by decide +kernel) c2414trl_closed c2414trr_closed
theorem c2414t_closed : every (GhostNGram.checkLocal c2414M c2414S 3) c2414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1756949766151913) c2414tl c2414tr (by decide +kernel) c2414tl_closed c2414tr_closed
noncomputable def c2414 : VerifiedNonhalting4 := ⟨c2414M,
  GhostNGram.check_neverHalts c2414M c2414S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2414t_closed)⟩
noncomputable def c2415M : Machine 4 := unpackMachine4 393437477
noncomputable def c2415tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf33f3000cf00f30000c03330cccc03f30
noncomputable def c2415tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc4ccf130fc4c0f133cf0c031003c40cf1
noncomputable def c2415tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3900) c2415tlll c2415tllr
noncomputable def c2415tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33f4c0fd033f400fd300f4c33d33cf700fd
noncomputable def c2415tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c8cffdcc0c80ffd00ff703fd30ff70ffd
noncomputable def c2415tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c2415tlrl c2415tlrr
noncomputable def c2415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c2415tll c2415tlr
noncomputable def c2415trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03b3ff20c03b33f20f3cb3cf20cfc83ff2
noncomputable def c2415trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3b3cce00f38c0ceccc383f0ecfc3b30ce
noncomputable def c2415trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c2415trll c2415trlr
noncomputable def c2415trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff0ccfc30ff0f33c330f0c33c303f0f3cc3cc30c3cc33030c0fce33f3b3fce0c30c03c3
noncomputable def c2415tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c2415trl c2415trr
noncomputable def c2415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2415tl c2415tr
noncomputable def c2415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2415t⟩
theorem c2415tlll_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415tlll.values = true := by
  decide +kernel
theorem c2415tllr_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415tllr.values = true := by
  decide +kernel
theorem c2415tll_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3900) c2415tlll c2415tllr (by decide +kernel) c2415tlll_closed c2415tllr_closed
theorem c2415tlrl_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415tlrl.values = true := by
  decide +kernel
theorem c2415tlrr_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415tlrr.values = true := by
  decide +kernel
theorem c2415tlr_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c2415tlrl c2415tlrr (by decide +kernel) c2415tlrl_closed c2415tlrr_closed
theorem c2415tl_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c2415tll c2415tlr (by decide +kernel) c2415tll_closed c2415tlr_closed
theorem c2415trll_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415trll.values = true := by
  decide +kernel
theorem c2415trlr_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415trlr.values = true := by
  decide +kernel
theorem c2415trl_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c2415trll c2415trlr (by decide +kernel) c2415trll_closed c2415trlr_closed
theorem c2415trr_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415trr.values = true := by
  decide +kernel
theorem c2415tr_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c2415trl c2415trr (by decide +kernel) c2415trl_closed c2415trr_closed
theorem c2415t_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2415tl c2415tr (by decide +kernel) c2415tl_closed c2415tr_closed
noncomputable def c2415 : VerifiedNonhalting4 := ⟨c2415M,
  GhostNGram.check_neverHalts c2415M c2415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2415t_closed)⟩
noncomputable def c2416M : Machine 4 := unpackMachine4 393437497
noncomputable def c2416tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03130cf00f3c33cf00f30000c03330cccc0033c
noncomputable def c2416tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfd300f4c33d33cf4c3f1303c40cf1333c7003d
noncomputable def c2416tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2416tll c2416tlr
noncomputable def c2416trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ce0fc3b3f0e30338330ecc0c8300ecc03b330e
noncomputable def c2416trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0c03c30cf0c3cc33030c30c3cc30f3cc3
noncomputable def c2416tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c2416trl c2416trr
noncomputable def c2416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c2416tl c2416tr
noncomputable def c2416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2416t⟩
theorem c2416tll_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416tll.values = true := by
  decide +kernel
theorem c2416tlr_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416tlr.values = true := by
  decide +kernel
theorem c2416tl_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2416tll c2416tlr (by decide +kernel) c2416tll_closed c2416tlr_closed
theorem c2416trl_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416trl.values = true := by
  decide +kernel
theorem c2416trr_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416trr.values = true := by
  decide +kernel
theorem c2416tr_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c2416trl c2416trr (by decide +kernel) c2416trl_closed c2416trr_closed
theorem c2416t_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c2416tl c2416tr (by decide +kernel) c2416tl_closed c2416tr_closed
noncomputable def c2416 : VerifiedNonhalting4 := ⟨c2416M,
  GhostNGram.check_neverHalts c2416M c2416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2416t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c2417M : Machine 4 := unpackMachine4 393437537
noncomputable def c2417tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031003c40f3c00cf0c33c33cf00cf00f3c33330000c0333003cc33cf0
noncomputable def c2417tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccfd00ff4c0fd30cf4cf3d033f4cff1c00f403f1033c4ccf130fc4c03d
noncomputable def c2417tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c2417tll c2417tlr
noncomputable def c2417trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccecf33830cecfc38c0cecc338330eccc38300e33ff73032cc0383f0e
noncomputable def c2417trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0f3fc30cf0f33c303f0c3cc3cf30c30c3cff38c0c3cc30c03c3
noncomputable def c2417tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c2417trl c2417trr
noncomputable def c2417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2417tl c2417tr
noncomputable def c2417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2417t⟩
theorem c2417tll_closed : every (GhostNGram.checkLocal c2417M c2417S 2) c2417tll.values = true := by
  decide +kernel
theorem c2417tlr_closed : every (GhostNGram.checkLocal c2417M c2417S 2) c2417tlr.values = true := by
  decide +kernel
theorem c2417tl_closed : every (GhostNGram.checkLocal c2417M c2417S 2) c2417tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c2417tll c2417tlr (by decide +kernel) c2417tll_closed c2417tlr_closed
theorem c2417trl_closed : every (GhostNGram.checkLocal c2417M c2417S 2) c2417trl.values = true := by
  decide +kernel
theorem c2417trr_closed : every (GhostNGram.checkLocal c2417M c2417S 2) c2417trr.values = true := by
  decide +kernel
theorem c2417tr_closed : every (GhostNGram.checkLocal c2417M c2417S 2) c2417tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c2417trl c2417trr (by decide +kernel) c2417trl_closed c2417trr_closed
theorem c2417t_closed : every (GhostNGram.checkLocal c2417M c2417S 2) c2417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2417tl c2417tr (by decide +kernel) c2417tl_closed c2417tr_closed
noncomputable def c2417 : VerifiedNonhalting4 := ⟨c2417M,
  GhostNGram.check_neverHalts c2417M c2417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2417t_closed)⟩
noncomputable def c2418M : Machine 4 := unpackMachine4 393437557
noncomputable def c2418tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x1b4c80c501856856000000140400000000000c50175d74e79b4de4610015d39e6d37918415d74e79b4de461000053000000050115d74e65e2de4610000531978b7918400574e65e2de4610000014001979b300000000000000c00000001e6d3203003a15a100065e6d61d75d39978b79184
noncomputable def c2418tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x15d38065e2e17914c85600065e2db5d3a158001978b6d15d75d6d379174e4000575b4de45d3900575d6d379174e5d75d75b4de45d3915d75d78b79174e4000575e2de45d3900575d78b79174e4000531979b4e121005314000000647568565000000191d00000578b79174c5d75d75e2de45d39
noncomputable def c2418tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1709626133) c2418tll c2418tlr
noncomputable def c2418trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x15d75978b78e4675d3a100065e58b8000575978b78e468568560000075058000015e6d320c0e00014c0000075058574e8400197962e5a15850000001c09d3a158065e6d3850053050000001c09d75d39979b4e17975d74e01978b85e4575d39979b4e17974e85600001985e4000014000000c0e
noncomputable def c2418trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x1d74e85979b4de5b75d3a101978b796c574e85979b4de5b00532101978b796c000530000065e53856856000019794c574e84065e2de5b3a15a10000005998014c84065e6d64e75d3a101979b5938575d75e6d378e4675d75d65e2de3918015d75e6d378e4675d75d79b4de3918000001979b4c803
noncomputable def c2418tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 393457321742143046) c2418trl c2418trr
noncomputable def c2418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 393453090883428729) c2418tl c2418tr
noncomputable def c2418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 6 0x65e79b4de65e2de01979b00001965e6d301978b79b4c8000000), (unpackWindows 16 4 6 0x3a15a175d3a115d3a100532175d75d15d75d00575d00015d85685674e85675d74e15d74e00574e00014c000005000000), c2418t⟩
theorem c2418tll_closed : every (GhostNGram.checkLocal c2418M c2418S 3) c2418tll.values = true := by
  decide +kernel
theorem c2418tlr_closed : every (GhostNGram.checkLocal c2418M c2418S 3) c2418tlr.values = true := by
  decide +kernel
theorem c2418tl_closed : every (GhostNGram.checkLocal c2418M c2418S 3) c2418tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1709626133) c2418tll c2418tlr (by decide +kernel) c2418tll_closed c2418tlr_closed
theorem c2418trl_closed : every (GhostNGram.checkLocal c2418M c2418S 3) c2418trl.values = true := by
  decide +kernel
theorem c2418trr_closed : every (GhostNGram.checkLocal c2418M c2418S 3) c2418trr.values = true := by
  decide +kernel
theorem c2418tr_closed : every (GhostNGram.checkLocal c2418M c2418S 3) c2418tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 393457321742143046) c2418trl c2418trr (by decide +kernel) c2418trl_closed c2418trr_closed
theorem c2418t_closed : every (GhostNGram.checkLocal c2418M c2418S 3) c2418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 393453090883428729) c2418tl c2418tr (by decide +kernel) c2418tl_closed c2418tr_closed
noncomputable def c2418 : VerifiedNonhalting4 := ⟨c2418M,
  GhostNGram.check_neverHalts c2418M c2418S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2418t_closed)⟩
noncomputable def c2419M : Machine 4 := unpackMachine4 393437577
noncomputable def c2419tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303c40cf1300c40f3c33cf000f100cf03f30cfcc33330000c0333003cc0c33c
noncomputable def c2419tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ff4cffdc33f4c0fd033f4ccfd003f4c33d33cf7003d30fc4cff1300f700fd
noncomputable def c2419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2419tll c2419tlr
noncomputable def c2419trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc33b3ccecfc3b330e0fc38c0cecc0380ff20c03b3cf2033c83cf200fc8330e
noncomputable def c2419trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff0f3fc30cf0c03c330f0f33c30f30c30c3cc30f3fce30f3b33ce3030f3cc3
noncomputable def c2419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c2419trl c2419trr
noncomputable def c2419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2419tl c2419tr
noncomputable def c2419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2419t⟩
theorem c2419tll_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419tll.values = true := by
  decide +kernel
theorem c2419tlr_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419tlr.values = true := by
  decide +kernel
theorem c2419tl_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2419tll c2419tlr (by decide +kernel) c2419tll_closed c2419tlr_closed
theorem c2419trl_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419trl.values = true := by
  decide +kernel
theorem c2419trr_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419trr.values = true := by
  decide +kernel
theorem c2419tr_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c2419trl c2419trr (by decide +kernel) c2419trl_closed c2419trr_closed
theorem c2419t_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2419tl c2419tr (by decide +kernel) c2419tl_closed c2419tr_closed
noncomputable def c2419 : VerifiedNonhalting4 := ⟨c2419M,
  GhostNGram.check_neverHalts c2419M c2419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2419t_closed)⟩
noncomputable def c2420M : Machine 4 := unpackMachine4 393437597
noncomputable def c2420tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c4c33c03cf0cf3ccccc00f30000c003300ccc0033c
noncomputable def c2420tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfd300f4c33d33cf4c3f1303c40cf1333c7003d
noncomputable def c2420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2420tll c2420tlr
noncomputable def c2420trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ce0fc3b3f0e30338330ecc0c8300ecc03b330e
noncomputable def c2420trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c3cf30c03c30cf0c0cc33030c30c3cc30c3cc3
noncomputable def c2420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c2420trl c2420trr
noncomputable def c2420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c2420tl c2420tr
noncomputable def c2420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2420t⟩
theorem c2420tll_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420tll.values = true := by
  decide +kernel
theorem c2420tlr_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420tlr.values = true := by
  decide +kernel
theorem c2420tl_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2420tll c2420tlr (by decide +kernel) c2420tll_closed c2420tlr_closed
theorem c2420trl_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420trl.values = true := by
  decide +kernel
theorem c2420trr_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420trr.values = true := by
  decide +kernel
theorem c2420tr_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c2420trl c2420trr (by decide +kernel) c2420trl_closed c2420trr_closed
theorem c2420t_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c2420tl c2420tr (by decide +kernel) c2420tl_closed c2420tr_closed
noncomputable def c2420 : VerifiedNonhalting4 := ⟨c2420M,
  GhostNGram.check_neverHalts c2420M c2420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2420t_closed)⟩
noncomputable def c2421M : Machine 4 := unpackMachine4 457437217
noncomputable def c2421tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d03c70f1cfc733100c30310cc4f31
noncomputable def c2421tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccb3fd30cb0fd0cf733d03f43fd
noncomputable def c2421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2421tll c2421tlr
noncomputable def c2421trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33380cec338c0ef3c8ff2ffc8f0e
noncomputable def c2421trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f0c3cf38fce030ccc3
noncomputable def c2421tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2421trl c2421trr
noncomputable def c2421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2421tl c2421tr
noncomputable def c2421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2421t⟩
theorem c2421tll_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421tll.values = true := by
  decide +kernel
theorem c2421tlr_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421tlr.values = true := by
  decide +kernel
theorem c2421tl_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2421tll c2421tlr (by decide +kernel) c2421tll_closed c2421tlr_closed
theorem c2421trl_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421trl.values = true := by
  decide +kernel
theorem c2421trr_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421trr.values = true := by
  decide +kernel
theorem c2421tr_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2421trl c2421trr (by decide +kernel) c2421trl_closed c2421trr_closed
theorem c2421t_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2421tl c2421tr (by decide +kernel) c2421tl_closed c2421tr_closed
noncomputable def c2421 : VerifiedNonhalting4 := ⟨c2421M,
  GhostNGram.check_neverHalts c2421M c2421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2421t_closed)⟩
noncomputable def c2422M : Machine 4 := unpackMachine4 8265437217
noncomputable def c2422tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30f400f1c00f4c331000c0c031330c4cf31
noncomputable def c2422tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccccb3032cf0cb03fdc3cf700fdc33f70ffd
noncomputable def c2422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197437) c2422tll c2422tlr
noncomputable def c2422trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333383c0e3033b3ff2cc3cb3cf2ccfc8300e
noncomputable def c2422trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303cc3c333f0cc0c333f3833030fc0cccc3
noncomputable def c2422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c2422trl c2422trr
noncomputable def c2422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c2422tl c2422tr
noncomputable def c2422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2422t⟩
theorem c2422tll_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tll.values = true := by
  decide +kernel
theorem c2422tlr_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tlr.values = true := by
  decide +kernel
theorem c2422tl_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197437) c2422tll c2422tlr (by decide +kernel) c2422tll_closed c2422tlr_closed
theorem c2422trl_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422trl.values = true := by
  decide +kernel
theorem c2422trr_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422trr.values = true := by
  decide +kernel
theorem c2422tr_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c2422trl c2422trr (by decide +kernel) c2422trl_closed c2422trr_closed
theorem c2422t_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c2422tl c2422tr (by decide +kernel) c2422tl_closed c2422tr_closed
noncomputable def c2422 : VerifiedNonhalting4 := ⟨c2422M,
  GhostNGram.check_neverHalts c2422M c2422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2422t_closed)⟩
noncomputable def c2423M : Machine 4 := unpackMachine4 14665437217
noncomputable def c2423tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f100f733103c70f133c0ff000c0c303cc3031
noncomputable def c2423tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff23038c323cc8cf2c3f43fd0cf733d03f73fd
noncomputable def c2423tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2423tll c2423tlr
noncomputable def c2423trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303cc0c003c00cc030f3b3ce033b0ce3338fce
noncomputable def c2423trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc03fc0fc33f0f0f3c3030f0c3330cfc3
noncomputable def c2423tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c2423trl c2423trr
noncomputable def c2423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2423tl c2423tr
noncomputable def c2423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2423t⟩
theorem c2423tll_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423tll.values = true := by
  decide +kernel
theorem c2423tlr_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423tlr.values = true := by
  decide +kernel
theorem c2423tl_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2423tll c2423tlr (by decide +kernel) c2423tll_closed c2423tlr_closed
theorem c2423trl_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423trl.values = true := by
  decide +kernel
theorem c2423trr_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423trr.values = true := by
  decide +kernel
theorem c2423tr_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c2423trl c2423trr (by decide +kernel) c2423trl_closed c2423trr_closed
theorem c2423t_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2423tl c2423tr (by decide +kernel) c2423tl_closed c2423tr_closed
noncomputable def c2423 : VerifiedNonhalting4 := ⟨c2423M,
  GhostNGram.check_neverHalts c2423M c2423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2423t_closed)⟩
noncomputable def c2424M : Machine 4 := unpackMachine4 21065437217
noncomputable def c2424tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003d300f4cf31003c403f1300c4cc31000c000f0033c0c331
noncomputable def c2424tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33032cf0cb0cfdc0ff70ffdc3cf4cf3d330f7033d30cf700fd
noncomputable def c2424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199741) c2424tll c2424tlr
noncomputable def c2424trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccce0f3383c0e3033830ceccfcb3ff2cfccb30f2cf3c8300e
noncomputable def c2424trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f00cfc3cc330f0ccfc33030c30c333f3833030fc0cccc3
noncomputable def c2424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c2424trl c2424trr
noncomputable def c2424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c2424tl c2424tr
noncomputable def c2424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2424t⟩
theorem c2424tll_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424tll.values = true := by
  decide +kernel
theorem c2424tlr_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424tlr.values = true := by
  decide +kernel
theorem c2424tl_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199741) c2424tll c2424tlr (by decide +kernel) c2424tll_closed c2424tlr_closed
theorem c2424trl_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424trl.values = true := by
  decide +kernel
theorem c2424trr_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424trr.values = true := by
  decide +kernel
theorem c2424tr_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c2424trl c2424trr (by decide +kernel) c2424trl_closed c2424trr_closed
theorem c2424t_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c2424tl c2424tr (by decide +kernel) c2424tl_closed c2424tr_closed
noncomputable def c2424 : VerifiedNonhalting4 := ⟨c2424M,
  GhostNGram.check_neverHalts c2424M c2424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2424t_closed)⟩
noncomputable def c2425M : Machine 4 := unpackMachine4 713437337
noncomputable def c2425tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf033300c330303c30000c03030030c0c00c
noncomputable def c2425tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4cc3130cc730cc30c33330c0c330c031
noncomputable def c2425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c2425tll c2425tlr
noncomputable def c2425trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3cb3c32ccccb00fdc30f7033d003f73032
noncomputable def c2425trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fccccf300fccc3ce0f038c0ce33338c0f3
noncomputable def c2425tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2425trl c2425trr
noncomputable def c2425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c2425tl c2425tr
noncomputable def c2425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c2425t⟩
theorem c2425tll_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425tll.values = true := by
  decide +kernel
theorem c2425tlr_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425tlr.values = true := by
  decide +kernel
theorem c2425tl_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c2425tll c2425tlr (by decide +kernel) c2425tll_closed c2425tlr_closed
theorem c2425trl_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425trl.values = true := by
  decide +kernel
theorem c2425trr_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425trr.values = true := by
  decide +kernel
theorem c2425tr_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2425trl c2425trr (by decide +kernel) c2425trl_closed c2425trr_closed
theorem c2425t_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c2425tl c2425tr (by decide +kernel) c2425tl_closed c2425tr_closed
noncomputable def c2425 : VerifiedNonhalting4 := ⟨c2425M,
  GhostNGram.check_neverHalts c2425M c2425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2425t_closed)⟩
noncomputable def c2426M : Machine 4 := unpackMachine4 713437537
noncomputable def c2426tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c40ff13fff00ffc0fff0c0310cff0c0fc3c3f00ff0000c033f0cc0f0f3fc
noncomputable def c2426tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30ffccc0f30cf383fce0cfcf30320c0380ffd303f4c3fd33ff4c0ce
noncomputable def c2426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c2426tl c2426tr
noncomputable def c2426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2426t⟩
theorem c2426tl_closed : every (GhostNGram.checkLocal c2426M c2426S 2) c2426tl.values = true := by
  decide +kernel
theorem c2426tr_closed : every (GhostNGram.checkLocal c2426M c2426S 2) c2426tr.values = true := by
  decide +kernel
theorem c2426t_closed : every (GhostNGram.checkLocal c2426M c2426S 2) c2426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c2426tl c2426tr (by decide +kernel) c2426tl_closed c2426tr_closed
noncomputable def c2426 : VerifiedNonhalting4 := ⟨c2426M,
  GhostNGram.check_neverHalts c2426M c2426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2426t_closed)⟩
noncomputable def c2427M : Machine 4 := unpackMachine4 1033437237
noncomputable def c2427tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00f4c0fd300c400f103fc400cc00f300ff0000c033f0000300fcc
noncomputable def c2427tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcc3fce303cc33f30c038c0ce03ff4cffdcc0c833ce
noncomputable def c2427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2427tl c2427tr
noncomputable def c2427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2427t⟩
theorem c2427tl_closed : every (GhostNGram.checkLocal c2427M c2427S 2) c2427tl.values = true := by
  decide +kernel
theorem c2427tr_closed : every (GhostNGram.checkLocal c2427M c2427S 2) c2427tr.values = true := by
  decide +kernel
theorem c2427t_closed : every (GhostNGram.checkLocal c2427M c2427S 2) c2427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2427tl c2427tr (by decide +kernel) c2427tl_closed c2427tr_closed
noncomputable def c2427 : VerifiedNonhalting4 := ⟨c2427M,
  GhostNGram.check_neverHalts c2427M c2427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2427t_closed)⟩
noncomputable def c2428M : Machine 4 := unpackMachine4 1033437257
noncomputable def c2428tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fd30ff40ff1c00f4c0fd03f30c031000c033f003fc000f1
noncomputable def c2428tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffccc0f30cfcc0ff33033833ce33ff730320c0383fce
noncomputable def c2428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2428tl c2428tr
noncomputable def c2428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2428t⟩
theorem c2428tl_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428tl.values = true := by
  decide +kernel
theorem c2428tr_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428tr.values = true := by
  decide +kernel
theorem c2428t_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2428tl c2428tr (by decide +kernel) c2428tl_closed c2428tr_closed
noncomputable def c2428 : VerifiedNonhalting4 := ⟨c2428M,
  GhostNGram.check_neverHalts c2428M c2428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2428t_closed)⟩
noncomputable def c2429M : Machine 4 := unpackMachine4 1033437277
noncomputable def c2429tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3fd03ff4c0fdc00f400fd00ff4c031003c40ff0000c033f003f300ff1
noncomputable def c2429tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc3ff3303cc03f30cfcc33ce03f38c0cecc0c8300e00f383fce
noncomputable def c2429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2429tl c2429tr
noncomputable def c2429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2429t⟩
theorem c2429tl_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429tl.values = true := by
  decide +kernel
theorem c2429tr_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429tr.values = true := by
  decide +kernel
theorem c2429t_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2429tl c2429tr (by decide +kernel) c2429tl_closed c2429tr_closed
noncomputable def c2429 : VerifiedNonhalting4 := ⟨c2429M,
  GhostNGram.check_neverHalts c2429M c2429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2429t_closed)⟩
noncomputable def c2430M : Machine 4 := unpackMachine4 1033437337
noncomputable def c2430tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcc33f300ff000f30c3cccfcc033f0000c00f300fcc333f0
noncomputable def c2430tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfd333f4c03d33cf4c0fd03fc4cff1003c40cf130fc7003d
noncomputable def c2430tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c2430tll c2430tlr
noncomputable def c2430trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333ce0ff3b30cecf33833ce0c0383f0e03ff4cffdcc0c8c0ce
noncomputable def c2430trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3cffcc33f3ccfcc0ff30f3cf3cf3303cc30f3cc3cc03f3
noncomputable def c2430tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c2430trl c2430trr
noncomputable def c2430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2430tl c2430tr
noncomputable def c2430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c2430t⟩
theorem c2430tll_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430tll.values = true := by
  decide +kernel
theorem c2430tlr_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430tlr.values = true := by
  decide +kernel
theorem c2430tl_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c2430tll c2430tlr (by decide +kernel) c2430tll_closed c2430tlr_closed
theorem c2430trl_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430trl.values = true := by
  decide +kernel
theorem c2430trr_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430trr.values = true := by
  decide +kernel
theorem c2430tr_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c2430trl c2430trr (by decide +kernel) c2430trl_closed c2430trr_closed
theorem c2430t_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2430tl c2430tr (by decide +kernel) c2430tl_closed c2430tr_closed
noncomputable def c2430 : VerifiedNonhalting4 := ⟨c2430M,
  GhostNGram.check_neverHalts c2430M c2430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2430t_closed)⟩
noncomputable def c2431M : Machine 4 := unpackMachine4 1033437357
noncomputable def c2431tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3fd03ff4c0fd03fc7003d00ff4c03103cc40ff0000c033f003f3000f1
noncomputable def c2431tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc3ff30ff38c0f30cfccc0ce0cf383ff2cc0c833f20c0380fce
noncomputable def c2431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2431tl c2431tr
noncomputable def c2431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2431t⟩
theorem c2431tl_closed : every (GhostNGram.checkLocal c2431M c2431S 2) c2431tl.values = true := by
  decide +kernel
theorem c2431tr_closed : every (GhostNGram.checkLocal c2431M c2431S 2) c2431tr.values = true := by
  decide +kernel
theorem c2431t_closed : every (GhostNGram.checkLocal c2431M c2431S 2) c2431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2431tl c2431tr (by decide +kernel) c2431tl_closed c2431tr_closed
noncomputable def c2431 : VerifiedNonhalting4 := ⟨c2431M,
  GhostNGram.check_neverHalts c2431M c2431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2431t_closed)⟩
noncomputable def c2432M : Machine 4 := unpackMachine4 1033437377
noncomputable def c2432tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffd33ff4ccfdc00f4c0fd30ff4c031003c40ff0000c033f003f300ff1
noncomputable def c2432tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc3ff30ff38c0f30cfcc300e3033803f203cc80cf203fc833ce
noncomputable def c2432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2432tl c2432tr
noncomputable def c2432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2432t⟩
theorem c2432tl_closed : every (GhostNGram.checkLocal c2432M c2432S 2) c2432tl.values = true := by
  decide +kernel
theorem c2432tr_closed : every (GhostNGram.checkLocal c2432M c2432S 2) c2432tr.values = true := by
  decide +kernel
theorem c2432t_closed : every (GhostNGram.checkLocal c2432M c2432S 2) c2432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2432tl c2432tr (by decide +kernel) c2432tl_closed c2432tr_closed
noncomputable def c2432 : VerifiedNonhalting4 := ⟨c2432M,
  GhostNGram.check_neverHalts c2432M c2432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2432t_closed)⟩
noncomputable def c2433M : Machine 4 := unpackMachine4 1033437397
noncomputable def c2433tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30ff4c0fd333f4c03d03fc7003d33cf400f103f30c03103fc00030033c033f000f3003f1
noncomputable def c2433tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff30cfcc0ff30c3cc0f33303cc3cf30cf3830ce0f338300e33ff73032303383fce
noncomputable def c2433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2433tl c2433tr
noncomputable def c2433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2433t⟩
theorem c2433tl_closed : every (GhostNGram.checkLocal c2433M c2433S 2) c2433tl.values = true := by
  decide +kernel
theorem c2433tr_closed : every (GhostNGram.checkLocal c2433M c2433S 2) c2433tr.values = true := by
  decide +kernel
theorem c2433t_closed : every (GhostNGram.checkLocal c2433M c2433S 2) c2433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2433tl c2433tr (by decide +kernel) c2433tl_closed c2433tr_closed
noncomputable def c2433 : VerifiedNonhalting4 := ⟨c2433M,
  GhostNGram.check_neverHalts c2433M c2433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2433t_closed)⟩
noncomputable def c2434M : Machine 4 := unpackMachine4 1033437477
noncomputable def c2434tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff40ff1c00f4c0fd03ff0c031000c033f003fc000f1
noncomputable def c2434tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffccc0f30cfcc0ff33033833ce33ff730320c0383fce
noncomputable def c2434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2434tl c2434tr
noncomputable def c2434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2434t⟩
theorem c2434tl_closed : every (GhostNGram.checkLocal c2434M c2434S 2) c2434tl.values = true := by
  decide +kernel
theorem c2434tr_closed : every (GhostNGram.checkLocal c2434M c2434S 2) c2434tr.values = true := by
  decide +kernel
theorem c2434t_closed : every (GhostNGram.checkLocal c2434M c2434S 2) c2434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2434tl c2434tr (by decide +kernel) c2434tl_closed c2434tr_closed
noncomputable def c2434 : VerifiedNonhalting4 := ⟨c2434M,
  GhostNGram.check_neverHalts c2434M c2434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2434t_closed)⟩
noncomputable def c2435M : Machine 4 := unpackMachine4 1033437537
noncomputable def c2435tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff40ff1c00f4c0fd03ff0c031000c033f003fc000f1
noncomputable def c2435tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffccc0f30cfcc0ff33033833ce33ff730320c0383fce
noncomputable def c2435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2435tl c2435tr
noncomputable def c2435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2435t⟩
theorem c2435tl_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435tl.values = true := by
  decide +kernel
theorem c2435tr_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435tr.values = true := by
  decide +kernel
theorem c2435t_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2435tl c2435tr (by decide +kernel) c2435tl_closed c2435tr_closed
noncomputable def c2435 : VerifiedNonhalting4 := ⟨c2435M,
  GhostNGram.check_neverHalts c2435M c2435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2435t_closed)⟩
noncomputable def c2436M : Machine 4 := unpackMachine4 1033437557
noncomputable def c2436tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff40ff1c00f4c0fd03ff0c031000c033f003fc000f1
noncomputable def c2436tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffccc0f30cfcc0ff33033833ce33ff730320c0383fce
noncomputable def c2436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2436tl c2436tr
noncomputable def c2436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2436t⟩
theorem c2436tl_closed : every (GhostNGram.checkLocal c2436M c2436S 2) c2436tl.values = true := by
  decide +kernel
theorem c2436tr_closed : every (GhostNGram.checkLocal c2436M c2436S 2) c2436tr.values = true := by
  decide +kernel
theorem c2436t_closed : every (GhostNGram.checkLocal c2436M c2436S 2) c2436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2436tl c2436tr (by decide +kernel) c2436tl_closed c2436tr_closed
noncomputable def c2436 : VerifiedNonhalting4 := ⟨c2436M,
  GhostNGram.check_neverHalts c2436M c2436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2436t_closed)⟩
noncomputable def c2437M : Machine 4 := unpackMachine4 1033437577
noncomputable def c2437tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fd03ff40ff1c00f4c0fd03ff0c031000c033f003fc000f1
noncomputable def c2437tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffccc0f30cfcc0ff33033833cecc0c80ff20c0383fce
noncomputable def c2437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2437tl c2437tr
noncomputable def c2437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2437t⟩
theorem c2437tl_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437tl.values = true := by
  decide +kernel
theorem c2437tr_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437tr.values = true := by
  decide +kernel
theorem c2437t_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2437tl c2437tr (by decide +kernel) c2437tl_closed c2437tr_closed
noncomputable def c2437 : VerifiedNonhalting4 := ⟨c2437M,
  GhostNGram.check_neverHalts c2437M c2437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2437t_closed)⟩
noncomputable def c2438M : Machine 4 := unpackMachine4 1033437597
noncomputable def c2438tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff40ff1c00f4c0fd03ff0c031000c033f003fc000f1
noncomputable def c2438tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffccc0f30cfcc0ff33033833ce33ff730320c0383fce
noncomputable def c2438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2438tl c2438tr
noncomputable def c2438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2438t⟩
theorem c2438tl_closed : every (GhostNGram.checkLocal c2438M c2438S 2) c2438tl.values = true := by
  decide +kernel
theorem c2438tr_closed : every (GhostNGram.checkLocal c2438M c2438S 2) c2438tr.values = true := by
  decide +kernel
theorem c2438t_closed : every (GhostNGram.checkLocal c2438M c2438S 2) c2438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2438tl c2438tr (by decide +kernel) c2438tl_closed c2438tr_closed
noncomputable def c2438 : VerifiedNonhalting4 := ⟨c2438M,
  GhostNGram.check_neverHalts c2438M c2438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2438t_closed)⟩
noncomputable def c2439M : Machine 4 := unpackMachine4 8777437217
noncomputable def c2439tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcff1c00f733f130fc433f103fc4c031003c43f30000c00f30cfcc00cf1
noncomputable def c2439tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff4cffd30ff433fdccff40cfd333f7cf3df00f4cf3d303f403fd
noncomputable def c2439tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c2439tll c2439tlr
noncomputable def c2439trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f30c3cc3fce0cf3b33cecff38f0cecf338c0ce0c0383f0ecc338fcce
noncomputable def c2439trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3ccfcf03fcc3ff3cffcc03f30cfcf3cf33c3cc3cf33f3cf33f3
noncomputable def c2439tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c2439trl c2439trr
noncomputable def c2439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2439tl c2439tr
noncomputable def c2439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 5 3 2 0xfcc3300), c2439t⟩
theorem c2439tll_closed : every (GhostNGram.checkLocal c2439M c2439S 2) c2439tll.values = true := by
  decide +kernel
theorem c2439tlr_closed : every (GhostNGram.checkLocal c2439M c2439S 2) c2439tlr.values = true := by
  decide +kernel
theorem c2439tl_closed : every (GhostNGram.checkLocal c2439M c2439S 2) c2439tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c2439tll c2439tlr (by decide +kernel) c2439tll_closed c2439tlr_closed
theorem c2439trl_closed : every (GhostNGram.checkLocal c2439M c2439S 2) c2439trl.values = true := by
  decide +kernel
theorem c2439trr_closed : every (GhostNGram.checkLocal c2439M c2439S 2) c2439trr.values = true := by
  decide +kernel
theorem c2439tr_closed : every (GhostNGram.checkLocal c2439M c2439S 2) c2439tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c2439trl c2439trr (by decide +kernel) c2439trl_closed c2439trr_closed
theorem c2439t_closed : every (GhostNGram.checkLocal c2439M c2439S 2) c2439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2439tl c2439tr (by decide +kernel) c2439tl_closed c2439tr_closed
noncomputable def c2439 : VerifiedNonhalting4 := ⟨c2439M,
  GhostNGram.check_neverHalts c2439M c2439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2439t_closed)⟩
noncomputable def c2440M : Machine 4 := unpackMachine4 21577437217
noncomputable def c2440tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff40ffdf00f4c0fd30ff433f103fc4c031000c00ff0003c7003d
noncomputable def c2440tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcc0fff3c3cc33f303fcc33ce0ff38c0cecc0c8300e3c338c0f3
noncomputable def c2440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2440tl c2440tr
noncomputable def c2440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2440t⟩
theorem c2440tl_closed : every (GhostNGram.checkLocal c2440M c2440S 2) c2440tl.values = true := by
  decide +kernel
theorem c2440tr_closed : every (GhostNGram.checkLocal c2440M c2440S 2) c2440tr.values = true := by
  decide +kernel
theorem c2440t_closed : every (GhostNGram.checkLocal c2440M c2440S 2) c2440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2440tl c2440tr (by decide +kernel) c2440tl_closed c2440tr_closed
noncomputable def c2440 : VerifiedNonhalting4 := ⟨c2440M,
  GhostNGram.check_neverHalts c2440M c2440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2440t_closed)⟩
noncomputable def c2441M : Machine 4 := unpackMachine4 8905437217
noncomputable def c2441tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00f40cf130fc4cff1cfcc0c031000c00f300fcc000f1
noncomputable def c2441tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0e33ff730320c038ccfd33cf4c0fd033f4c3fd
noncomputable def c2441tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c2441tll c2441tlr
noncomputable def c2441trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf30c3cf30f30f3cf3fcecc33b3cceccf38c0f3
noncomputable def c2441trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf00f3cc3cf03f3c3ff30cfcf33f303fcf3ff3
noncomputable def c2441tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c2441trl c2441trr
noncomputable def c2441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c2441tl c2441tr
noncomputable def c2441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c2441t⟩
theorem c2441tll_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441tll.values = true := by
  decide +kernel
theorem c2441tlr_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441tlr.values = true := by
  decide +kernel
theorem c2441tl_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c2441tll c2441tlr (by decide +kernel) c2441tll_closed c2441tlr_closed
theorem c2441trl_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441trl.values = true := by
  decide +kernel
theorem c2441trr_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441trr.values = true := by
  decide +kernel
theorem c2441tr_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c2441trl c2441trr (by decide +kernel) c2441trl_closed c2441trr_closed
theorem c2441t_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c2441tl c2441tr (by decide +kernel) c2441tl_closed c2441tr_closed
noncomputable def c2441 : VerifiedNonhalting4 := ⟨c2441M,
  GhostNGram.check_neverHalts c2441M c2441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2441t_closed)⟩
noncomputable def c2442M : Machine 4 := unpackMachine4 21705437217
noncomputable def c2442tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffdc00f4c0fd30ff400f1000c00ff0300c40ff1
noncomputable def c2442tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc33f30ffcc3fce0c038c0ce0cf38c0f3
noncomputable def c2442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2442tl c2442tr
noncomputable def c2442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2442t⟩
theorem c2442tl_closed : every (GhostNGram.checkLocal c2442M c2442S 2) c2442tl.values = true := by
  decide +kernel
theorem c2442tr_closed : every (GhostNGram.checkLocal c2442M c2442S 2) c2442tr.values = true := by
  decide +kernel
theorem c2442t_closed : every (GhostNGram.checkLocal c2442M c2442S 2) c2442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2442tl c2442tr (by decide +kernel) c2442tl_closed c2442tr_closed
noncomputable def c2442 : VerifiedNonhalting4 := ⟨c2442M,
  GhostNGram.check_neverHalts c2442M c2442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2442t_closed)⟩
noncomputable def c2443M : Machine 4 := unpackMachine4 1673445277
noncomputable def c2443tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf1c33c4ccf1f03c700f1303c40cf1300c7c330c00330330000c0033030cc000f1
noncomputable def c2443tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0cfc030cc0cffcc3b330e3cc3800c3cc03b30320c03bfcf1cf3c4fcf1000c8330e
noncomputable def c2443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c2443tl c2443tr
noncomputable def c2443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2443t⟩
theorem c2443tl_closed : every (GhostNGram.checkLocal c2443M c2443S 2) c2443tl.values = true := by
  decide +kernel
theorem c2443tr_closed : every (GhostNGram.checkLocal c2443M c2443S 2) c2443tr.values = true := by
  decide +kernel
theorem c2443t_closed : every (GhostNGram.checkLocal c2443M c2443S 2) c2443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c2443tl c2443tr (by decide +kernel) c2443tl_closed c2443tr_closed
noncomputable def c2443 : VerifiedNonhalting4 := ⟨c2443M,
  GhostNGram.check_neverHalts c2443M c2443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2443t_closed)⟩
noncomputable def c2444M : Machine 4 := unpackMachine4 1737445277
noncomputable def c2444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4032ccc4f3103c4031c0c40cc00c000cc330331
noncomputable def c2444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3c0cfc33c3cf30380c333cbcf2003b0c3
noncomputable def c2444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2444tl c2444tr
noncomputable def c2444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2444t⟩
theorem c2444tl_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tl.values = true := by
  decide +kernel
theorem c2444tr_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tr.values = true := by
  decide +kernel
theorem c2444t_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2444tl c2444tr (by decide +kernel) c2444tl_closed c2444tr_closed
noncomputable def c2444 : VerifiedNonhalting4 := ⟨c2444M,
  GhostNGram.check_neverHalts c2444M c2444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2444t_closed)⟩
noncomputable def c2445M : Machine 4 := unpackMachine4 1801445277
noncomputable def c2445tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x63187566f459790007ba900187566f440c61d59bd101500000a06579000028100000000600a87000081cbc9c00020700000003281
noncomputable def c2445tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x65e403ab2e80002b34616bcae000247805400eacba43a00000e0a4e80000382bc987566f44a828000382bc8a0000e08002800040e
noncomputable def c2445tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2527082159057) c2445tll c2445tlr
noncomputable def c2445trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x932e03aa59a5792b3465e032e03aa5998cb80ea9669318acd197af262b3465e0018acd19780c62b3465e6318acd19799792b3465e
noncomputable def c2445trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f2b9d59a4b032e756692d8cb9d59a4b932e756692ca87000754365e4001dc5e5790007717000a756688ef270007543
noncomputable def c2445tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548608791) c2445trl c2445trr
noncomputable def c2445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2575102291130) c2445tl c2445tr
noncomputable def c2445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3ab203a80038000), (unpackWindows 16 3 5 0xbcaf265d8cb819795e4cbcaf27150ebc9926318c6018c001802a00028000), c2445t⟩
theorem c2445tll_closed : every (GhostNGram.checkLocal c2445M c2445S 2) c2445tll.values = true := by
  decide +kernel
theorem c2445tlr_closed : every (GhostNGram.checkLocal c2445M c2445S 2) c2445tlr.values = true := by
  decide +kernel
theorem c2445tl_closed : every (GhostNGram.checkLocal c2445M c2445S 2) c2445tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2527082159057) c2445tll c2445tlr (by decide +kernel) c2445tll_closed c2445tlr_closed
theorem c2445trl_closed : every (GhostNGram.checkLocal c2445M c2445S 2) c2445trl.values = true := by
  decide +kernel
theorem c2445trr_closed : every (GhostNGram.checkLocal c2445M c2445S 2) c2445trr.values = true := by
  decide +kernel
theorem c2445tr_closed : every (GhostNGram.checkLocal c2445M c2445S 2) c2445tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548608791) c2445trl c2445trr (by decide +kernel) c2445trl_closed c2445trr_closed
theorem c2445t_closed : every (GhostNGram.checkLocal c2445M c2445S 2) c2445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2575102291130) c2445tl c2445tr (by decide +kernel) c2445tl_closed c2445tr_closed
noncomputable def c2445 : VerifiedNonhalting4 := ⟨c2445M,
  GhostNGram.check_neverHalts c2445M c2445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2445t_closed)⟩
noncomputable def c2446M : Machine 4 := unpackMachine4 1865445277
noncomputable def c2446tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d062b92764da18ae65d9368600077647418001dd936862b9276400187572b20006495cac800000000600a86000071c74180001c70006655cac8
noncomputable def c2446tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x63a1ccaafc41b4724abf163a1c92afc41b4732abf10000ae576c41b400eabf101500000a058e800002810000000ca058e800eabf1
noncomputable def c2446tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1994521155428) c2446tlll c2446tllr
noncomputable def c2446tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d0bab92caada2eae672ab68b8007caa742e001f2ab68bab92caa000a00010390c7000081e740a0000e090c70000382831c0000e0a0c7000081e
noncomputable def c2446tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x431c757219800d9d5c4560037257115800de55c456831d25733290c7655ccca431c757332a0c71d5ccca431d257332a0c7655ccca
noncomputable def c2446tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1995997551786) c2446tlrl c2446tlrr
noncomputable def c2446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722225595266) c2446tll c2446tlr
noncomputable def c2446trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2c95c9230037257248c0002b92617000a757248c00d9d5c923831d95721980540007617431d257219a0c7495c866431d95721998e80007617
noncomputable def c2446trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x63a1ccab8cd8e8724ae330151ccab8cc1b4732ae3363a003ab8cc054724ae330037957248c05400eae3306d003ab8cc1b4724ae33
noncomputable def c2446trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 777373987) c2446trll c2446trlr
noncomputable def c2446trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x831c757250f6862b9953b7418ae654ed0c71d5c943da18ae494edd062b9253bda18001d4edd06000753b2a18ae494eca862b9953b
noncomputable def c2446trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xae499bd8e8725965f06d1cce597d8e8733965f06d003e597d8e800f965f831d257250d0c7655c943831d957250c1b4725965f
noncomputable def c2446trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1153007208771) c2446trrl c2446trrr
noncomputable def c2446tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723165148475) c2446trl c2446trr
noncomputable def c2446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2252472698982) c2446tl c2446tr
noncomputable def c2446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x32ae495c3ab8ae655c9732ae49403a80038000), (unpackWindows 11 3 5 0x6d8e8418e431ce833686150c06d002a00028000), c2446t⟩
theorem c2446tlll_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tlll.values = true := by
  decide +kernel
theorem c2446tllr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tllr.values = true := by
  decide +kernel
theorem c2446tll_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1994521155428) c2446tlll c2446tllr (by decide +kernel) c2446tlll_closed c2446tllr_closed
theorem c2446tlrl_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tlrl.values = true := by
  decide +kernel
theorem c2446tlrr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tlrr.values = true := by
  decide +kernel
theorem c2446tlr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1995997551786) c2446tlrl c2446tlrr (by decide +kernel) c2446tlrl_closed c2446tlrr_closed
theorem c2446tl_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722225595266) c2446tll c2446tlr (by decide +kernel) c2446tll_closed c2446tlr_closed
theorem c2446trll_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trll.values = true := by
  decide +kernel
theorem c2446trlr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trlr.values = true := by
  decide +kernel
theorem c2446trl_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 777373987) c2446trll c2446trlr (by decide +kernel) c2446trll_closed c2446trlr_closed
theorem c2446trrl_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trrl.values = true := by
  decide +kernel
theorem c2446trrr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trrr.values = true := by
  decide +kernel
theorem c2446trr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1153007208771) c2446trrl c2446trrr (by decide +kernel) c2446trrl_closed c2446trrr_closed
theorem c2446tr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723165148475) c2446trl c2446trr (by decide +kernel) c2446trl_closed c2446trr_closed
theorem c2446t_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2252472698982) c2446tl c2446tr (by decide +kernel) c2446tl_closed c2446tr_closed
noncomputable def c2446 : VerifiedNonhalting4 := ⟨c2446M,
  GhostNGram.check_neverHalts c2446M c2446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2446t_closed)⟩
noncomputable def c2447M : Machine 4 := unpackMachine4 1673445297
noncomputable def c2447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cff038c32303800333c40f1c3c400c00c3030c0c7cf1
noncomputable def c2447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2447t⟩
theorem c2447t_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447t.values = true := by
  decide +kernel
noncomputable def c2447 : VerifiedNonhalting4 := ⟨c2447M,
  GhostNGram.check_neverHalts c2447M c2447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2447t_closed)⟩
noncomputable def c2448M : Machine 4 := unpackMachine4 1801445297
noncomputable def c2448tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1003c700f1303c7030c000c3000c00c30c031
noncomputable def c2448tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33332c0cc8c3320cccb3032333c40032c00c80332
noncomputable def c2448tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c2448tll c2448tlr
noncomputable def c2448trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c3ccc3800030030cc30ecc038030ec0c38330e
noncomputable def c2448trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf3033c0ccfc333c3cc30330f0cc33330f3cc3
noncomputable def c2448tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49347) c2448trl c2448trr
noncomputable def c2448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2448tl c2448tr
noncomputable def c2448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c2448t⟩
theorem c2448tll_closed : every (GhostNGram.checkLocal c2448M c2448S 2) c2448tll.values = true := by
  decide +kernel
theorem c2448tlr_closed : every (GhostNGram.checkLocal c2448M c2448S 2) c2448tlr.values = true := by
  decide +kernel
theorem c2448tl_closed : every (GhostNGram.checkLocal c2448M c2448S 2) c2448tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c2448tll c2448tlr (by decide +kernel) c2448tll_closed c2448tlr_closed
theorem c2448trl_closed : every (GhostNGram.checkLocal c2448M c2448S 2) c2448trl.values = true := by
  decide +kernel
theorem c2448trr_closed : every (GhostNGram.checkLocal c2448M c2448S 2) c2448trr.values = true := by
  decide +kernel
theorem c2448tr_closed : every (GhostNGram.checkLocal c2448M c2448S 2) c2448tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49347) c2448trl c2448trr (by decide +kernel) c2448trl_closed c2448trr_closed
theorem c2448t_closed : every (GhostNGram.checkLocal c2448M c2448S 2) c2448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2448tl c2448tr (by decide +kernel) c2448tl_closed c2448tr_closed
noncomputable def c2448 : VerifiedNonhalting4 := ⟨c2448M,
  GhostNGram.check_neverHalts c2448M c2448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2448t_closed)⟩
noncomputable def c2449M : Machine 4 := unpackMachine4 2441445297
noncomputable def c2449tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xba8a0000e08002800050e8520000ef4617500002810000000ca04aa28000382a41c96e6131d0a0009834001c96e6130aa7000081c0000000060290a0000180ba9c00020700550000281
noncomputable def c2449tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3a004b699e0e8012da6785d404b72ee1480000a27015404b72ee148373375f85d4001dc5d4e800004830154001dc5caa700096c2000a96e66aa90ba5b99aaba9c0025b080003733717
noncomputable def c2449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2820585555214) c2449tl c2449tr
noncomputable def c2449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x4b7204b40048000), (unpackWindows 13 3 5 0x521774290a420e801d0a41d7538aa7000e85d402a80028000), c2449t⟩
theorem c2449tl_closed : every (GhostNGram.checkLocal c2449M c2449S 2) c2449tl.values = true := by
  decide +kernel
theorem c2449tr_closed : every (GhostNGram.checkLocal c2449M c2449S 2) c2449tr.values = true := by
  decide +kernel
theorem c2449t_closed : every (GhostNGram.checkLocal c2449M c2449S 2) c2449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2820585555214) c2449tl c2449tr (by decide +kernel) c2449tl_closed c2449tr_closed
noncomputable def c2449 : VerifiedNonhalting4 := ⟨c2449M,
  GhostNGram.check_neverHalts c2449M c2449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2449t_closed)⟩
noncomputable def c2450M : Machine 4 := unpackMachine4 2505445297
noncomputable def c2450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0f130c8c0e0f3303100c000c03300f1
noncomputable def c2450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3cff3c3cc3f3cfcc00f
noncomputable def c2450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c2450tl c2450tr
noncomputable def c2450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2450t⟩
theorem c2450tl_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tl.values = true := by
  decide +kernel
theorem c2450tr_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tr.values = true := by
  decide +kernel
theorem c2450t_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c2450tl c2450tr (by decide +kernel) c2450tl_closed c2450tr_closed
noncomputable def c2450 : VerifiedNonhalting4 := ⟨c2450M,
  GhostNGram.check_neverHalts c2450M c2450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2450t_closed)⟩
noncomputable def c2451M : Machine 4 := unpackMachine4 1289445337
noncomputable def c2451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33cc0ef3c4c32f0380f1c3c400c00c3030c0c4cf1
noncomputable def c2451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2451t⟩
theorem c2451t_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451t.values = true := by
  decide +kernel
noncomputable def c2451 : VerifiedNonhalting4 := ⟨c2451M,
  GhostNGram.check_neverHalts c2451M c2451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2451t_closed)⟩
noncomputable def c2452M : Machine 4 := unpackMachine4 1673445377
noncomputable def c2452tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300ccc3330030cc0c30c30cc00300c0c000c00330000330c0c
noncomputable def c2452tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c80032300cb3032303c40cf1330c4c331003c4ccf1
noncomputable def c2452tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c2452tll c2452tlr
noncomputable def c2452trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf038300ecc0383c0eccccb30f20f0cb3c3230ccb3cf2
noncomputable def c2452trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f3c00cf3033ccccfcc30c3cc3ccc3800c30c30f3cc3
noncomputable def c2452tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c2452trl c2452trr
noncomputable def c2452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c2452tl c2452tr
noncomputable def c2452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c2452t⟩
theorem c2452tll_closed : every (GhostNGram.checkLocal c2452M c2452S 2) c2452tll.values = true := by
  decide +kernel
theorem c2452tlr_closed : every (GhostNGram.checkLocal c2452M c2452S 2) c2452tlr.values = true := by
  decide +kernel
theorem c2452tl_closed : every (GhostNGram.checkLocal c2452M c2452S 2) c2452tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c2452tll c2452tlr (by decide +kernel) c2452tll_closed c2452tlr_closed
theorem c2452trl_closed : every (GhostNGram.checkLocal c2452M c2452S 2) c2452trl.values = true := by
  decide +kernel
theorem c2452trr_closed : every (GhostNGram.checkLocal c2452M c2452S 2) c2452trr.values = true := by
  decide +kernel
theorem c2452tr_closed : every (GhostNGram.checkLocal c2452M c2452S 2) c2452tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c2452trl c2452trr (by decide +kernel) c2452trl_closed c2452trr_closed
theorem c2452t_closed : every (GhostNGram.checkLocal c2452M c2452S 2) c2452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c2452tl c2452tr (by decide +kernel) c2452tl_closed c2452tr_closed
noncomputable def c2452 : VerifiedNonhalting4 := ⟨c2452M,
  GhostNGram.check_neverHalts c2452M c2452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2452t_closed)⟩
noncomputable def c2453M : Machine 4 := unpackMachine4 1801445377
noncomputable def c2453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332cccb032c3c403230cb031ccc430c00c000c03300f1
noncomputable def c2453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf330c0cfc33cf0e030c30e33c8c0ecc3b0c3
noncomputable def c2453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2453tl c2453tr
noncomputable def c2453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2453t⟩
theorem c2453tl_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453tl.values = true := by
  decide +kernel
theorem c2453tr_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453tr.values = true := by
  decide +kernel
theorem c2453t_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2453tl c2453tr (by decide +kernel) c2453tl_closed c2453tr_closed
noncomputable def c2453 : VerifiedNonhalting4 := ⟨c2453M,
  GhostNGram.check_neverHalts c2453M c2453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2453t_closed)⟩
noncomputable def c2454M : Machine 4 := unpackMachine4 1801445397
noncomputable def c2454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf2ccc8f3230c8032c0c833203c7031ccc430c00c000c03330f1
noncomputable def c2454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf033f0c3330f0cfcc0f0030c0cf0e0c3b30e000c0c3
noncomputable def c2454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2454tl c2454tr
noncomputable def c2454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2454t⟩
theorem c2454tl_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454tl.values = true := by
  decide +kernel
theorem c2454tr_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454tr.values = true := by
  decide +kernel
theorem c2454t_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2454tl c2454tr (by decide +kernel) c2454tl_closed c2454tr_closed
noncomputable def c2454 : VerifiedNonhalting4 := ⟨c2454M,
  GhostNGram.check_neverHalts c2454M c2454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2454t_closed)⟩
noncomputable def c2455M : Machine 4 := unpackMachine4 2377445397
noncomputable def c2455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf00ccc0ef03b033f3c70f133c703100c000c03c4c32
noncomputable def c2455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2455t⟩
theorem c2455t_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455t.values = true := by
  decide +kernel
noncomputable def c2455 : VerifiedNonhalting4 := ⟨c2455M,
  GhostNGram.check_neverHalts c2455M c2455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2455t_closed)⟩
noncomputable def c2456M : Machine 4 := unpackMachine4 2441445397
noncomputable def c2456tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c800f1cc0c80ccc000c3000c00330c031
noncomputable def c2456tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c0ff33033c033303fc8300e300cc03f3
noncomputable def c2456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c2456tl c2456tr
noncomputable def c2456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2456t⟩
theorem c2456tl_closed : every (GhostNGram.checkLocal c2456M c2456S 2) c2456tl.values = true := by
  decide +kernel
theorem c2456tr_closed : every (GhostNGram.checkLocal c2456M c2456S 2) c2456tr.values = true := by
  decide +kernel
theorem c2456t_closed : every (GhostNGram.checkLocal c2456M c2456S 2) c2456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c2456tl c2456tr (by decide +kernel) c2456tl_closed c2456tr_closed
noncomputable def c2456 : VerifiedNonhalting4 := ⟨c2456M,
  GhostNGram.check_neverHalts c2456M c2456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2456t_closed)⟩
noncomputable def c2457M : Machine 4 := unpackMachine4 1545445577
noncomputable def c2457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfcf0cc0e0f0cfc303cb0f130cb03100c003c03c70f2
noncomputable def c2457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2457t⟩
theorem c2457t_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457t.values = true := by
  decide +kernel
noncomputable def c2457 : VerifiedNonhalting4 := ⟨c2457M,
  GhostNGram.check_neverHalts c2457M c2457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2457t_closed)⟩
noncomputable def c2458M : Machine 4 := unpackMachine4 2185445577
noncomputable def c2458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc8cf2f3c80f2c3c4c32c3cb0310ff33fc03f003000f303cc3f00f1
noncomputable def c2458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfffcf3f33fccc0e3fcbff20fcc0cf
noncomputable def c2458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2458tl c2458tr
noncomputable def c2458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2458t⟩
theorem c2458tl_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458tl.values = true := by
  decide +kernel
theorem c2458tr_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458tr.values = true := by
  decide +kernel
theorem c2458t_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2458tl c2458tr (by decide +kernel) c2458tl_closed c2458tr_closed
noncomputable def c2458 : VerifiedNonhalting4 := ⟨c2458M,
  GhostNGram.check_neverHalts c2458M c2458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2458t_closed)⟩
noncomputable def c2459M : Machine 4 := unpackMachine4 1801445597
noncomputable def c2459t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cf0333cc0c30ccc8300e0330c00f1cc0c8033c000c3003c300c40332
noncomputable def c2459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2459t⟩
theorem c2459t_closed : every (GhostNGram.checkLocal c2459M c2459S 2) c2459t.values = true := by
  decide +kernel
noncomputable def c2459 : VerifiedNonhalting4 := ⟨c2459M,
  GhostNGram.check_neverHalts c2459M c2459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2459t_closed)⟩
noncomputable def c2460M : Machine 4 := unpackMachine4 1865445597
noncomputable def c2460tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0c8c0f1033c4ccf1c00f0c031000c00330c0cc000f1
noncomputable def c2460tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cf3030c0c0f3303c3303cc038330eccc3b3303
noncomputable def c2460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2460tl c2460tr
noncomputable def c2460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2460t⟩
theorem c2460tl_closed : every (GhostNGram.checkLocal c2460M c2460S 2) c2460tl.values = true := by
  decide +kernel
theorem c2460tr_closed : every (GhostNGram.checkLocal c2460M c2460S 2) c2460tr.values = true := by
  decide +kernel
theorem c2460t_closed : every (GhostNGram.checkLocal c2460M c2460S 2) c2460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2460tl c2460tr (by decide +kernel) c2460tl_closed c2460tr_closed
noncomputable def c2460 : VerifiedNonhalting4 := ⟨c2460M,
  GhostNGram.check_neverHalts c2460M c2460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2460t_closed)⟩
noncomputable def c2461M : Machine 4 := unpackMachine4 2441445597
noncomputable def c2461t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033c0fcf303cc0ff20c0380ff3cc0c8c031003c403fc000c3003c03ff033f2
noncomputable def c2461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2461t⟩
theorem c2461t_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461t.values = true := by
  decide +kernel
noncomputable def c2461 : VerifiedNonhalting4 := ⟨c2461M,
  GhostNGram.check_neverHalts c2461M c2461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2461t_closed)⟩
noncomputable def c2462M : Machine 4 := unpackMachine4 2953469217
noncomputable def c2462tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf1f3c40f10cc7331c3c7f3000c733000c03303cc3031
noncomputable def c2462tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf340323337ccd0f3730d033700dcfc400d0c370cd
noncomputable def c2462tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2462tll c2462tlr
noncomputable def c2462trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330e3c3bc0ec038c0e0c383f23fc80f20cc8f3233c800e
noncomputable def c2462trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfcf0c0cfc33c0c3c30c3ce0338cce3f383c3
noncomputable def c2462tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c2462trl c2462trr
noncomputable def c2462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2462tl c2462tr
noncomputable def c2462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2462t⟩
theorem c2462tll_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462tll.values = true := by
  decide +kernel
theorem c2462tlr_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462tlr.values = true := by
  decide +kernel
theorem c2462tl_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2462tll c2462tlr (by decide +kernel) c2462tll_closed c2462tlr_closed
theorem c2462trl_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462trl.values = true := by
  decide +kernel
theorem c2462trr_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462trr.values = true := by
  decide +kernel
theorem c2462tr_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c2462trl c2462trr (by decide +kernel) c2462trl_closed c2462trr_closed
theorem c2462t_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2462tl c2462tr (by decide +kernel) c2462tl_closed c2462tr_closed
noncomputable def c2462 : VerifiedNonhalting4 := ⟨c2462M,
  GhostNGram.check_neverHalts c2462M c2462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2462t_closed)⟩
noncomputable def c2463M : Machine 4 := unpackMachine4 3593469217
noncomputable def c2463tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ff000c03f0cfc3ff0
noncomputable def c2463tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf340cdc33400dcfc4ff1ffc700d
noncomputable def c2463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2463tll c2463tlr
noncomputable def c2463trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce30380cec338c323f37fcd00c800e
noncomputable def c2463trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f0f3033ffce0f3b3ce3f380f3
noncomputable def c2463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2463trl c2463trr
noncomputable def c2463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2463tl c2463tr
noncomputable def c2463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2463t⟩
theorem c2463tll_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tll.values = true := by
  decide +kernel
theorem c2463tlr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tlr.values = true := by
  decide +kernel
theorem c2463tl_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2463tll c2463tlr (by decide +kernel) c2463tll_closed c2463tlr_closed
theorem c2463trl_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463trl.values = true := by
  decide +kernel
theorem c2463trr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463trr.values = true := by
  decide +kernel
theorem c2463tr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2463trl c2463trr (by decide +kernel) c2463trl_closed c2463trr_closed
theorem c2463t_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2463tl c2463tr (by decide +kernel) c2463tl_closed c2463tr_closed
noncomputable def c2463 : VerifiedNonhalting4 := ⟨c2463M,
  GhostNGram.check_neverHalts c2463M c2463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2463t_closed)⟩
noncomputable def c2464M : Machine 4 := unpackMachine4 2569493217
noncomputable def c2464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33cc0e0034c32f03b0f133c703100c303003c7cf1
noncomputable def c2464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2464t⟩
theorem c2464t_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464t.values = true := by
  decide +kernel
noncomputable def c2464 : VerifiedNonhalting4 := ⟨c2464M,
  GhostNGram.check_neverHalts c2464M c2464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2464t_closed)⟩
noncomputable def c2465M : Machine 4 := unpackMachine4 2953517217
noncomputable def c2465tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcdc03370c0d003c7000dc0c34c031330c40c30000c030300f0c0c331
noncomputable def c2465tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3333cc3cf00c0cc3033033c3c0e3000f30f2cf0cb33320c038cc03
noncomputable def c2465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2465tl c2465tr
noncomputable def c2465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c2465t⟩
theorem c2465tl_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465tl.values = true := by
  decide +kernel
theorem c2465tr_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465tr.values = true := by
  decide +kernel
theorem c2465t_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2465tl c2465tr (by decide +kernel) c2465tl_closed c2465tr_closed
noncomputable def c2465 : VerifiedNonhalting4 := ⟨c2465M,
  GhostNGram.check_neverHalts c2465M c2465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2465t_closed)⟩
noncomputable def c2466M : Machine 4 := unpackMachine4 5513445217
noncomputable def c2466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf000cc0ef03800ff3c70f133c703100c303003c4c32
noncomputable def c2466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2466t⟩
theorem c2466t_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466t.values = true := by
  decide +kernel
noncomputable def c2466 : VerifiedNonhalting4 := ⟨c2466M,
  GhostNGram.check_neverHalts c2466M c2466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2466t_closed)⟩
noncomputable def c2467M : Machine 4 := unpackMachine4 5641445217
noncomputable def c2467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2303b33230c83323ccb0f100cb33100c303103c7032
noncomputable def c2467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cf003c30fc33c0c3c30c003cc38f0e0c0ccc3
noncomputable def c2467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c2467tl c2467tr
noncomputable def c2467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2467t⟩
theorem c2467tl_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tl.values = true := by
  decide +kernel
theorem c2467tr_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tr.values = true := by
  decide +kernel
theorem c2467t_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c2467tl c2467tr (by decide +kernel) c2467tl_closed c2467tr_closed
noncomputable def c2467 : VerifiedNonhalting4 := ⟨c2467M,
  GhostNGram.check_neverHalts c2467M c2467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2467t_closed)⟩
noncomputable def c2468M : Machine 4 := unpackMachine4 5833493217
noncomputable def c2468tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c4ccf1f33c40cf1303c7c0f1c33c400f1f0cc0c031c0cc000300c0c0033030cc300f1
noncomputable def c2468tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0cfc003cc0cffcc3b330e3cc380033cc03b30320c03800cd3f3c7fcf1c0334330e
noncomputable def c2468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c2468tl c2468tr
noncomputable def c2468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2468t⟩
theorem c2468tl_closed : every (GhostNGram.checkLocal c2468M c2468S 2) c2468tl.values = true := by
  decide +kernel
theorem c2468tr_closed : every (GhostNGram.checkLocal c2468M c2468S 2) c2468tr.values = true := by
  decide +kernel
theorem c2468t_closed : every (GhostNGram.checkLocal c2468M c2468S 2) c2468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c2468tl c2468tr (by decide +kernel) c2468tl_closed c2468tr_closed
noncomputable def c2468 : VerifiedNonhalting4 := ⟨c2468M,
  GhostNGram.check_neverHalts c2468M c2468S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2468t_closed)⟩
noncomputable def c2469M : Machine 4 := unpackMachine4 5833501217
noncomputable def c2469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cd0cc733100c0c30c0c4f31
noncomputable def c2469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3f0cf0f3f3cf00cc00f33cbcf230380cf
noncomputable def c2469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2469tl c2469tr
noncomputable def c2469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2469t⟩
theorem c2469tl_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tl.values = true := by
  decide +kernel
theorem c2469tr_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tr.values = true := by
  decide +kernel
theorem c2469t_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2469tl c2469tr (by decide +kernel) c2469tl_closed c2469tr_closed
noncomputable def c2469 : VerifiedNonhalting4 := ⟨c2469M,
  GhostNGram.check_neverHalts c2469M c2469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2469t_closed)⟩
noncomputable def c2470M : Machine 4 := unpackMachine4 5833573217
noncomputable def c2470tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x156d5a5400056356950000000ca04aa70077cc801540000a0400055a3281000adac6aa0002c6adaa82ab601c6aa000036ad18000000000601d24800018000011ab4600002c6b1aa8
noncomputable def c2470tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x154001dc5caa7000091f2ab601dd598002b6ad50e000b1ab54394e900004832a8a0000e095b500038dd015438d5bb405556358b5015556d62d40550e358b501543be76e4002800050e
noncomputable def c2470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1436935011237) c2470tl c2470tr
noncomputable def c2470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1deb1a8e35ab6b1ac5b5880718d5adab40018000), (unpackWindows 6 3 5 0xaada9d22a9c02a80028000), c2470t⟩
theorem c2470tl_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470tl.values = true := by
  decide +kernel
theorem c2470tr_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470tr.values = true := by
  decide +kernel
theorem c2470t_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1436935011237) c2470tl c2470tr (by decide +kernel) c2470tl_closed c2470tr_closed
noncomputable def c2470 : VerifiedNonhalting4 := ⟨c2470M,
  GhostNGram.check_neverHalts c2470M c2470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2470t_closed)⟩
noncomputable def c2471M : Machine 4 := unpackMachine4 5833581217
noncomputable def c2471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc7cf10fc73f103c70f100c0c30c0c4cf1
noncomputable def c2471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33fcce00cc00f303bc0e03f70fd30c8cce
noncomputable def c2471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2471tl c2471tr
noncomputable def c2471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2471t⟩
theorem c2471tl_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tl.values = true := by
  decide +kernel
theorem c2471tr_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tr.values = true := by
  decide +kernel
theorem c2471t_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2471tl c2471tr (by decide +kernel) c2471tl_closed c2471tr_closed
noncomputable def c2471 : VerifiedNonhalting4 := ⟨c2471M,
  GhostNGram.check_neverHalts c2471M c2471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2471t_closed)⟩
noncomputable def c2472M : Machine 4 := unpackMachine4 6153453217
noncomputable def c2472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc703100c00f0c3c00f1
noncomputable def c2472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf00cc00f033cccec034c32303bcce
noncomputable def c2472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2472tl c2472tr
noncomputable def c2472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2472t⟩
theorem c2472tl_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472tl.values = true := by
  decide +kernel
theorem c2472tr_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472tr.values = true := by
  decide +kernel
theorem c2472t_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2472tl c2472tr (by decide +kernel) c2472tl_closed c2472tr_closed
noncomputable def c2472 : VerifiedNonhalting4 := ⟨c2472M,
  GhostNGram.check_neverHalts c2472M c2472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2472t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c2473M : Machine 4 := unpackMachine4 6153469217
noncomputable def c2473tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ff000c70310fc33f000c00f0c3c0ff0
noncomputable def c2473tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc0340cdc337ff10fc73f13fc400d
noncomputable def c2473tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2473tll c2473tlr
noncomputable def c2473trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3380cec338cce30c800e3f37fcd00c8c0e
noncomputable def c2473trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc3cc00f033c033cf38fceff380f3
noncomputable def c2473tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2473trl c2473trr
noncomputable def c2473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2473tl c2473tr
noncomputable def c2473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2473t⟩
theorem c2473tll_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473tll.values = true := by
  decide +kernel
theorem c2473tlr_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473tlr.values = true := by
  decide +kernel
theorem c2473tl_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2473tll c2473tlr (by decide +kernel) c2473tll_closed c2473tlr_closed
theorem c2473trl_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473trl.values = true := by
  decide +kernel
theorem c2473trr_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473trr.values = true := by
  decide +kernel
theorem c2473tr_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2473trl c2473trr (by decide +kernel) c2473trl_closed c2473trr_closed
theorem c2473t_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2473tl c2473tr (by decide +kernel) c2473tl_closed c2473tr_closed
noncomputable def c2473 : VerifiedNonhalting4 := ⟨c2473M,
  GhostNGram.check_neverHalts c2473M c2473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2473t_closed)⟩
noncomputable def c2474M : Machine 4 := unpackMachine4 6153493217
noncomputable def c2474tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22ad8016aa82a9c0027320aa8daacaa88aa36ab2aa0aad8016aa82aa2cab2aa22a8b2acaa80000000060000032ac180000acab2aa0002daacaa8
noncomputable def c2474tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x550139db9545404e76e551555958b101540b562c551502d58b1000156558555b50000b2501540000a0400000032810001560ca0405555958b1
noncomputable def c2474tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2381290970312) c2474tll c2474tlr
noncomputable def c2474trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa8b2ac5568aa2cab1558002800050e000acab1438002daac50e54540b559b4aa280003825455565591551500008d901540b559b62a88000382
noncomputable def c2474trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5454001dd1c05500077172a9c000247e2a7000091f2ab6002559a2ad80095668aa36ab1558aa880165568aa200595594e90000483
noncomputable def c2474tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732521219414) c2474trl c2474trr
noncomputable def c2474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22906754629) c2474tl c2474tr
noncomputable def c2474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x5816ad595b558cab00048000), (unpackWindows 10 3 5 0x22ad955b8aa255462a7154e545402a80028000), c2474t⟩
theorem c2474tll_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474tll.values = true := by
  decide +kernel
theorem c2474tlr_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474tlr.values = true := by
  decide +kernel
theorem c2474tl_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2381290970312) c2474tll c2474tlr (by decide +kernel) c2474tll_closed c2474tlr_closed
theorem c2474trl_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474trl.values = true := by
  decide +kernel
theorem c2474trr_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474trr.values = true := by
  decide +kernel
theorem c2474tr_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732521219414) c2474trl c2474trr (by decide +kernel) c2474trl_closed c2474trr_closed
theorem c2474t_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22906754629) c2474tl c2474tr (by decide +kernel) c2474tl_closed c2474tr_closed
noncomputable def c2474 : VerifiedNonhalting4 := ⟨c2474M,
  GhostNGram.check_neverHalts c2474M c2474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2474t_closed)⟩
noncomputable def c2475M : Machine 4 := unpackMachine4 6153509217
noncomputable def c2475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff1c0343f1cfc4ff1c0c40f100c00f0c3c30f1
noncomputable def c2475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f033f0cff338033f0c8c0e333800f
noncomputable def c2475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2475tl c2475tr
noncomputable def c2475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2475t⟩
theorem c2475tl_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475tl.values = true := by
  decide +kernel
theorem c2475tr_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475tr.values = true := by
  decide +kernel
theorem c2475t_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2475tl c2475tr (by decide +kernel) c2475tl_closed c2475tr_closed
noncomputable def c2475 : VerifiedNonhalting4 := ⟨c2475M,
  GhostNGram.check_neverHalts c2475M c2475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2475t_closed)⟩
noncomputable def c2476M : Machine 4 := unpackMachine4 6153573217
noncomputable def c2476tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x156d5a5400056356950000000ca04aa70009cc801540000a0400055a3281000b7ac6aa0002b6b1aa8000b1ac6aa000046ad1800000000060000036ad180000b7ab6aa0aad8017aa8
noncomputable def c2476tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x154001dc5caa7000091f2ab60025598002c6ad50e000b7ab54394e90000483000a000143805502f56ed2a8a0000e0805502f58b5015556d62d405556358b5015404e76e4002b6ad50e
noncomputable def c2476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1491695831973) c2476tl c2476tr
noncomputable def c2476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x2e0bd6b1ad5b5bd631ac5b58dead8d5adab40048000), (unpackWindows 5 3 5 0x155b2a9c02a80028000), c2476t⟩
theorem c2476tl_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476tl.values = true := by
  decide +kernel
theorem c2476tr_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476tr.values = true := by
  decide +kernel
theorem c2476t_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1491695831973) c2476tl c2476tr (by decide +kernel) c2476tl_closed c2476tr_closed
noncomputable def c2476 : VerifiedNonhalting4 := ⟨c2476M,
  GhostNGram.check_neverHalts c2476M c2476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2476t_closed)⟩
noncomputable def c2477M : Machine 4 := unpackMachine4 6153589217
noncomputable def c2477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4c32cfc4ff1ffc40f1c3c70f000c00f0c0c43f1
noncomputable def c2477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3c033003cccef3c8c0ef3380cf
noncomputable def c2477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2477tl c2477tr
noncomputable def c2477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2477t⟩
theorem c2477tl_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477tl.values = true := by
  decide +kernel
theorem c2477tr_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477tr.values = true := by
  decide +kernel
theorem c2477t_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2477tl c2477tr (by decide +kernel) c2477tl_closed c2477tr_closed
noncomputable def c2477 : VerifiedNonhalting4 := ⟨c2477M,
  GhostNGram.check_neverHalts c2477M c2477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2477t_closed)⟩
noncomputable def c2478M : Machine 4 := unpackMachine4 6281445217
noncomputable def c2478tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a980026ae8002800050e000a9ade2a80005eb7ab22a8a0000e0800024e93820000000060005500002810000000ca040005ea9382
noncomputable def c2478tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x154001d85c0001d274830001549d20c00056f5483749d7adeb294c70000483031c9adeb29d2726b7aca031d7adeb2a4e90000483
noncomputable def c2478tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2003333847754) c2478tll c2478tlr
noncomputable def c2478trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x197addd1d8e956f5bbb93a55bd6eec00626b774763a404d6eee4e90135bbb2a980001c7dd270000927015404d6ecc00656f5bbb
noncomputable def c2478trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d2756f595f031c04d657dd27013595f031d5bd657d8e95eb775793a40025d5d8e926b775793a49addd5e4e95eb7757
noncomputable def c2478tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1711812941655) c2478trl c2478trr
noncomputable def c2478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91166231) c2478tl c2478tr
noncomputable def c2478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f5ba6b7adea04d6f54a4e90013549ce938000), (unpackWindows 9 3 5 0x49d263a4e9380c7154c001802a80028000), c2478t⟩
theorem c2478tll_closed : every (GhostNGram.checkLocal c2478M c2478S 2) c2478tll.values = true := by
  decide +kernel
theorem c2478tlr_closed : every (GhostNGram.checkLocal c2478M c2478S 2) c2478tlr.values = true := by
  decide +kernel
theorem c2478tl_closed : every (GhostNGram.checkLocal c2478M c2478S 2) c2478tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2003333847754) c2478tll c2478tlr (by decide +kernel) c2478tll_closed c2478tlr_closed
theorem c2478trl_closed : every (GhostNGram.checkLocal c2478M c2478S 2) c2478trl.values = true := by
  decide +kernel
theorem c2478trr_closed : every (GhostNGram.checkLocal c2478M c2478S 2) c2478trr.values = true := by
  decide +kernel
theorem c2478tr_closed : every (GhostNGram.checkLocal c2478M c2478S 2) c2478tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1711812941655) c2478trl c2478trr (by decide +kernel) c2478trl_closed c2478trr_closed
theorem c2478t_closed : every (GhostNGram.checkLocal c2478M c2478S 2) c2478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91166231) c2478tl c2478tr (by decide +kernel) c2478tl_closed c2478tr_closed
noncomputable def c2478 : VerifiedNonhalting4 := ⟨c2478M,
  GhostNGram.check_neverHalts c2478M c2478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2478t_closed)⟩
noncomputable def c2479M : Machine 4 := unpackMachine4 7689461217
noncomputable def c2479tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333100c70310cc4f3000c0330ccc3f30
noncomputable def c2479tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330d003700d0c343f1c3c4cf1f3c73f1
noncomputable def c2479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2479tll c2479tlr
noncomputable def c2479trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c8f3233c83cdc334ccdf3373cd
noncomputable def c2479trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3cccef038f0efc38fce
noncomputable def c2479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2479trl c2479trr
noncomputable def c2479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2479tl c2479tr
noncomputable def c2479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2479t⟩
theorem c2479tll_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tll.values = true := by
  decide +kernel
theorem c2479tlr_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tlr.values = true := by
  decide +kernel
theorem c2479tl_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2479tll c2479tlr (by decide +kernel) c2479tll_closed c2479tlr_closed
theorem c2479trl_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479trl.values = true := by
  decide +kernel
theorem c2479trr_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479trr.values = true := by
  decide +kernel
theorem c2479tr_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2479trl c2479trr (by decide +kernel) c2479trl_closed c2479trr_closed
theorem c2479t_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2479tl c2479tr (by decide +kernel) c2479tl_closed c2479tr_closed
noncomputable def c2479 : VerifiedNonhalting4 := ⟨c2479M,
  GhostNGram.check_neverHalts c2479M c2479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2479t_closed)⟩
noncomputable def c2480M : Machine 4 := unpackMachine4 7689469217
noncomputable def c2480t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cfcc0c8300e00c3800f1000c03330300c40ccd
noncomputable def c2480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c2480t⟩
theorem c2480t_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480t.values = true := by
  decide +kernel
noncomputable def c2480 : VerifiedNonhalting4 := ⟨c2480M,
  GhostNGram.check_neverHalts c2480M c2480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2480t_closed)⟩
noncomputable def c2481M : Machine 4 := unpackMachine4 7689477217
noncomputable def c2481tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c32cccc80ccd33cc400f1cc0c8c031330c43330000c00c300fcc0c331
noncomputable def c2481tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf03c3cc0cf3333c300e0f03b33f2cc3cb3cf2cffc8030f
noncomputable def c2481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c2481tl c2481tr
noncomputable def c2481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2481t⟩
theorem c2481tl_closed : every (GhostNGram.checkLocal c2481M c2481S 2) c2481tl.values = true := by
  decide +kernel
theorem c2481tr_closed : every (GhostNGram.checkLocal c2481M c2481S 2) c2481tr.values = true := by
  decide +kernel
theorem c2481t_closed : every (GhostNGram.checkLocal c2481M c2481S 2) c2481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c2481tl c2481tr (by decide +kernel) c2481tl_closed c2481tr_closed
noncomputable def c2481 : VerifiedNonhalting4 := ⟨c2481M,
  GhostNGram.check_neverHalts c2481M c2481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2481t_closed)⟩
noncomputable def c2482M : Machine 4 := unpackMachine4 7689493217
noncomputable def c2482tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c400f1303c73330000c003300ccc0c031
noncomputable def c2482tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033c330eccc38300e03334cccdcc0cb300e
noncomputable def c2482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2482tl c2482tr
noncomputable def c2482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2482t⟩
theorem c2482tl_closed : every (GhostNGram.checkLocal c2482M c2482S 2) c2482tl.values = true := by
  decide +kernel
theorem c2482tr_closed : every (GhostNGram.checkLocal c2482M c2482S 2) c2482tr.values = true := by
  decide +kernel
theorem c2482t_closed : every (GhostNGram.checkLocal c2482M c2482S 2) c2482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2482tl c2482tr (by decide +kernel) c2482tl_closed c2482tr_closed
noncomputable def c2482 : VerifiedNonhalting4 := ⟨c2482M,
  GhostNGram.check_neverHalts c2482M c2482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2482t_closed)⟩
noncomputable def c2483M : Machine 4 := unpackMachine4 7689501577
noncomputable def c2483tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3281000aaacab27fc000aa0000028100005000f2ca8000000000018000000966b21800000093fb2180000aa3cab27fc
noncomputable def c2483tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x155f01e48dd9000aa3cb35fc9000aaac9fdfc92abf63cab263d000007f643281000003cb302810000001e598152abf6acab263d
noncomputable def c2483tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3445895809) c2483tll c2483tlr
noncomputable def c2483trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2abfb3cab2ab22abfb000f2aa2000059564feaa00005966b250e2abf6000f24650154500000382000050000050e0000593fb250e
noncomputable def c2483trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x155f9565596f00000ac9fd9170155f01e5596f000aa000079170000501e59ac20155f01e59b560155f9564fb76000003cb35917
noncomputable def c2483tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 752047375461042) c2483trl c2483trr
noncomputable def c2483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23500272487897) c2483tl c2483tr
noncomputable def c2483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 4 5 0xac9fd01e593cb359565501e5593fb2966b2acab23cab2000f29564f0000700000), (unpackWindows 4 4 5 0x155f000aa0000500000), c2483t⟩
theorem c2483tll_closed : every (GhostNGram.checkLocal c2483M c2483S 3) c2483tll.values = true := by
  decide +kernel
theorem c2483tlr_closed : every (GhostNGram.checkLocal c2483M c2483S 3) c2483tlr.values = true := by
  decide +kernel
theorem c2483tl_closed : every (GhostNGram.checkLocal c2483M c2483S 3) c2483tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3445895809) c2483tll c2483tlr (by decide +kernel) c2483tll_closed c2483tlr_closed
theorem c2483trl_closed : every (GhostNGram.checkLocal c2483M c2483S 3) c2483trl.values = true := by
  decide +kernel
theorem c2483trr_closed : every (GhostNGram.checkLocal c2483M c2483S 3) c2483trr.values = true := by
  decide +kernel
theorem c2483tr_closed : every (GhostNGram.checkLocal c2483M c2483S 3) c2483tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 752047375461042) c2483trl c2483trr (by decide +kernel) c2483trl_closed c2483trr_closed
theorem c2483t_closed : every (GhostNGram.checkLocal c2483M c2483S 3) c2483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23500272487897) c2483tl c2483tr (by decide +kernel) c2483tl_closed c2483tr_closed
noncomputable def c2483 : VerifiedNonhalting4 := ⟨c2483M,
  GhostNGram.check_neverHalts c2483M c2483S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2483t_closed)⟩
noncomputable def c2484M : Machine 4 := unpackMachine4 7817509217
noncomputable def c2484tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c80032cc0c80f0d03034030d0333400f130cc4cf31300c400300ccc03f30330c4000d
noncomputable def c2484tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf3333cc3cf0330c3c0e0030cc0cfcffcb3cf2ccfcb3f3200ccb3332cc3c8300e
noncomputable def c2484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2484tl c2484tr
noncomputable def c2484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2484t⟩
theorem c2484tl_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484tl.values = true := by
  decide +kernel
theorem c2484tr_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484tr.values = true := by
  decide +kernel
theorem c2484t_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2484tl c2484tr (by decide +kernel) c2484tl_closed c2484tr_closed
noncomputable def c2484 : VerifiedNonhalting4 := ⟨c2484M,
  GhostNGram.check_neverHalts c2484M c2484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2484t_closed)⟩
noncomputable def c2485M : Machine 4 := unpackMachine4 7881509217
noncomputable def c2485tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333373032033c4ccf103334c031003c43330000c00330cccc0c0f1
noncomputable def c2485tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333f330e0330cc0cfcc038030e0cccb33320c038330e
noncomputable def c2485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2485tl c2485tr
noncomputable def c2485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2485t⟩
theorem c2485tl_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485tl.values = true := by
  decide +kernel
theorem c2485tr_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485tr.values = true := by
  decide +kernel
theorem c2485t_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2485tl c2485tr (by decide +kernel) c2485tl_closed c2485tr_closed
noncomputable def c2485 : VerifiedNonhalting4 := ⟨c2485M,
  GhostNGram.check_neverHalts c2485M c2485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2485t_closed)⟩
noncomputable def c2486M : Machine 4 := unpackMachine4 7945509217
noncomputable def c2486tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccb3332cc0c800f1033373c3230cc4c031330c43330000c00c300fcc0cf31
noncomputable def c2486tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3cc0cf00c3c0f0f3333c300e0f03b33f2cc3cb3cf2cffc80cc3
noncomputable def c2486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c2486tl c2486tr
noncomputable def c2486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2486t⟩
theorem c2486tl_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486tl.values = true := by
  decide +kernel
theorem c2486tr_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486tr.values = true := by
  decide +kernel
theorem c2486t_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c2486tl c2486tr (by decide +kernel) c2486tl_closed c2486tr_closed
noncomputable def c2486 : VerifiedNonhalting4 := ⟨c2486M,
  GhostNGram.check_neverHalts c2486M c2486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2486t_closed)⟩
noncomputable def c2487M : Machine 4 := unpackMachine4 8073509217
noncomputable def c2487tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccd33334c0f1033c4ccf1cccc0c031000c003300ccc000f1
noncomputable def c2487tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333f330e0330cc0cf0c03b300e00cc83332cccc8330e
noncomputable def c2487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2487tl c2487tr
noncomputable def c2487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2487t⟩
theorem c2487tl_closed : every (GhostNGram.checkLocal c2487M c2487S 2) c2487tl.values = true := by
  decide +kernel
theorem c2487tr_closed : every (GhostNGram.checkLocal c2487M c2487S 2) c2487tr.values = true := by
  decide +kernel
theorem c2487t_closed : every (GhostNGram.checkLocal c2487M c2487S 2) c2487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2487tl c2487tr (by decide +kernel) c2487tl_closed c2487tr_closed
noncomputable def c2487 : VerifiedNonhalting4 := ⟨c2487M,
  GhostNGram.check_neverHalts c2487M c2487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2487t_closed)⟩
noncomputable def c2488M : Machine 4 := unpackMachine4 8137509217
noncomputable def c2488tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1003c4c0f130cc4cc3100cc4cf31cfcc00f300fcc03330000c00330cccc0c031
noncomputable def c2488tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c32cc0c83c3233f34cccd30f34303230334c30d33c34c00d30fc4cff1330340ccd
noncomputable def c2488tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2488tll c2488tlr
noncomputable def c2488trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330e0f03b3c0e0c03b33f2cffcb300e0f3c830f2cc3c83f320cccb3332cfccb3cf2
noncomputable def c2488trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3ccfcf3333cc0cf0333c03cf0330f33cecff3b30ce0fc3b3f0ecf33800cf
noncomputable def c2488tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c2488trl c2488trr
noncomputable def c2488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2488tl c2488tr
noncomputable def c2488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2488t⟩
theorem c2488tll_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488tll.values = true := by
  decide +kernel
theorem c2488tlr_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488tlr.values = true := by
  decide +kernel
theorem c2488tl_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2488tll c2488tlr (by decide +kernel) c2488tll_closed c2488tlr_closed
theorem c2488trl_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488trl.values = true := by
  decide +kernel
theorem c2488trr_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488trr.values = true := by
  decide +kernel
theorem c2488tr_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c2488trl c2488trr (by decide +kernel) c2488trl_closed c2488trr_closed
theorem c2488t_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2488tl c2488tr (by decide +kernel) c2488tl_closed c2488tr_closed
noncomputable def c2488 : VerifiedNonhalting4 := ⟨c2488M,
  GhostNGram.check_neverHalts c2488M c2488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2488t_closed)⟩
noncomputable def c2489M : Machine 4 := unpackMachine4 8201509217
noncomputable def c2489t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033c03320c0380cc3003c40ccd000c03330300c73032
noncomputable def c2489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2489t⟩
theorem c2489t_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489t.values = true := by
  decide +kernel
noncomputable def c2489 : VerifiedNonhalting4 := ⟨c2489M,
  GhostNGram.check_neverHalts c2489M c2489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2489t_closed)⟩
noncomputable def c2490M : Machine 4 := unpackMachine4 8265509217
noncomputable def c2490tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccccb3f32cf0c80ccdcc0c8033233cc4cc3130cc43f30000c03330300c400f1
noncomputable def c2490tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3cc0cf00c0c0cc33333c3c0e0000f3ff2cf3cb33f20c0380c03
noncomputable def c2490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2490tl c2490tr
noncomputable def c2490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2490t⟩
theorem c2490tl_closed : every (GhostNGram.checkLocal c2490M c2490S 2) c2490tl.values = true := by
  decide +kernel
theorem c2490tr_closed : every (GhostNGram.checkLocal c2490M c2490S 2) c2490tr.values = true := by
  decide +kernel
theorem c2490t_closed : every (GhostNGram.checkLocal c2490M c2490S 2) c2490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2490tl c2490tr (by decide +kernel) c2490tl_closed c2490tr_closed
noncomputable def c2490 : VerifiedNonhalting4 := ⟨c2490M,
  GhostNGram.check_neverHalts c2490M c2490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2490t_closed)⟩
noncomputable def c2491M : Machine 4 := unpackMachine4 8457509217
noncomputable def c2491tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c43f30cfcc33330000c003300ccc00f30
noncomputable def c2491tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c4c0f1033c4cf3100cc4c33103cc400f1
noncomputable def c2491tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c2491tlll c2491tllr
noncomputable def c2491tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf0cb30320f0c8cfcd33334c3cd0c0c8c0cd33c343f0d30c34cff130034cc0d0cc340ccd
noncomputable def c2491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c2491tll c2491tlr
noncomputable def c2491trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3cb30f20f3cb3f320cccb33320fcc830f2
noncomputable def c2491trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0380c0e0f038300eccfc83ff2cffcb300e
noncomputable def c2491trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2491trll c2491trlr
noncomputable def c2491trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f3cc3cf03f3ccccf3033c0ccf00f3c0cf3ccf3b3fcecc33b330e0fc3b3f0ecf33800cf
noncomputable def c2491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c2491trl c2491trr
noncomputable def c2491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2491tl c2491tr
noncomputable def c2491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2491t⟩
theorem c2491tlll_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491tlll.values = true := by
  decide +kernel
theorem c2491tllr_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491tllr.values = true := by
  decide +kernel
theorem c2491tll_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c2491tlll c2491tllr (by decide +kernel) c2491tlll_closed c2491tllr_closed
theorem c2491tlr_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491tlr.values = true := by
  decide +kernel
theorem c2491tl_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c2491tll c2491tlr (by decide +kernel) c2491tll_closed c2491tlr_closed
theorem c2491trll_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491trll.values = true := by
  decide +kernel
theorem c2491trlr_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491trlr.values = true := by
  decide +kernel
theorem c2491trl_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2491trll c2491trlr (by decide +kernel) c2491trll_closed c2491trlr_closed
theorem c2491trr_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491trr.values = true := by
  decide +kernel
theorem c2491tr_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c2491trl c2491trr (by decide +kernel) c2491trl_closed c2491trr_closed
theorem c2491t_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2491tl c2491tr (by decide +kernel) c2491tl_closed c2491tr_closed
noncomputable def c2491 : VerifiedNonhalting4 := ⟨c2491M,
  GhostNGram.check_neverHalts c2491M c2491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2491t_closed)⟩
noncomputable def c2492M : Machine 4 := unpackMachine4 8521509217
noncomputable def c2492tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccd33334c0f1033c4ccf1cccc0c031000c003300ccc000f1
noncomputable def c2492tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333f330e033ccc0cf0c03b300e00cc83332cccc8330e
noncomputable def c2492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2492tl c2492tr
noncomputable def c2492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2492t⟩
theorem c2492tl_closed : every (GhostNGram.checkLocal c2492M c2492S 2) c2492tl.values = true := by
  decide +kernel
theorem c2492tr_closed : every (GhostNGram.checkLocal c2492M c2492S 2) c2492tr.values = true := by
  decide +kernel
theorem c2492t_closed : every (GhostNGram.checkLocal c2492M c2492S 2) c2492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2492tl c2492tr (by decide +kernel) c2492tl_closed c2492tr_closed
noncomputable def c2492 : VerifiedNonhalting4 := ⟨c2492M,
  GhostNGram.check_neverHalts c2492M c2492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2492t_closed)⟩
noncomputable def c2493M : Machine 4 := unpackMachine4 8713509217
noncomputable def c2493tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd03334ccf1303c40cf103fc403f0300c43330000c00330cccc000f1
noncomputable def c2493tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf3333c0cf3ccc3833ce3033c300ecc0383332cc0c80332cccc8330e
noncomputable def c2493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c2493tl c2493tr
noncomputable def c2493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 4 3 2 0xcc3300), c2493t⟩
theorem c2493tl_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493tl.values = true := by
  decide +kernel
theorem c2493tr_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493tr.values = true := by
  decide +kernel
theorem c2493t_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c2493tl c2493tr (by decide +kernel) c2493tl_closed c2493tr_closed
noncomputable def c2493 : VerifiedNonhalting4 := ⟨c2493M,
  GhostNGram.check_neverHalts c2493M c2493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2493t_closed)⟩
noncomputable def c2494M : Machine 4 := unpackMachine4 8777509217
noncomputable def c2494tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f1033c4ccf1003c4c33133cc4c0f1300c43f30cfcc03330000c00330cccc0cc31
noncomputable def c2494tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0cb3c320c0c8c3cd33f37303203334cf0d30334cc0d33fc4c00d30c34cccd
noncomputable def c2494tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c2494tll c2494tlr
noncomputable def c2494trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3b330e0f038300ecc03b3c0eccfcb30f2cf3c83f320cccb3332cfccb3ff2
noncomputable def c2494trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3ccfcf0333c00cf3033ccccfcff3b3cceccf3b30cecfc3830ce0f3380cf3
noncomputable def c2494tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c2494trl c2494trr
noncomputable def c2494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2494tl c2494tr
noncomputable def c2494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2494t⟩
theorem c2494tll_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494tll.values = true := by
  decide +kernel
theorem c2494tlr_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494tlr.values = true := by
  decide +kernel
theorem c2494tl_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c2494tll c2494tlr (by decide +kernel) c2494tll_closed c2494tlr_closed
theorem c2494trl_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494trl.values = true := by
  decide +kernel
theorem c2494trr_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494trr.values = true := by
  decide +kernel
theorem c2494tr_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c2494trl c2494trr (by decide +kernel) c2494trl_closed c2494trr_closed
theorem c2494t_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2494tl c2494tr (by decide +kernel) c2494tl_closed c2494tr_closed
noncomputable def c2494 : VerifiedNonhalting4 := ⟨c2494M,
  GhostNGram.check_neverHalts c2494M c2494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2494t_closed)⟩
noncomputable def c2495M : Machine 4 := unpackMachine4 8841509217
noncomputable def c2495t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33033c300e00fc80ff2033cc0ccdcc0c8c031000c03330003c40332
noncomputable def c2495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2495t⟩
theorem c2495t_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495t.values = true := by
  decide +kernel
noncomputable def c2495 : VerifiedNonhalting4 := ⟨c2495M,
  GhostNGram.check_neverHalts c2495M c2495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2495t_closed)⟩
noncomputable def c2496M : Machine 4 := unpackMachine4 8905509217
noncomputable def c2496t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccc0cf0c0380cf300fcc0ccdcc0c8c031000c03330003c40332
noncomputable def c2496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2496t⟩
theorem c2496t_closed : every (GhostNGram.checkLocal c2496M c2496S 2) c2496t.values = true := by
  decide +kernel
noncomputable def c2496 : VerifiedNonhalting4 := ⟨c2496M,
  GhostNGram.check_neverHalts c2496M c2496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2496t_closed)⟩
noncomputable def c2497M : Machine 4 := unpackMachine4 7753517217
noncomputable def c2497tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19da0000281def0785e6e36ce80f0bd001580000a0400280f0bb0000000006001bc00f09a8def003c26a00041e179b8
noncomputable def c2497tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdef6784f78400d9e13de106f6784f7841b600f055d0000785dc5400042f3da1ded8001fb077b600f055d
noncomputable def c2497tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2497tll c2497tlr
noncomputable def c2497trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd9e1764edb3a00028781bd80f064edef603c193bb428000382def70bcf7877b61e177752b0a0000e08002800060e
noncomputable def c2497trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdef70bbb0cf7bd9e0ac3306f70bbb0cc00d9e0ac3300010bb900c05600078176768001e05c1bd9e0ac33
noncomputable def c2497tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3830471292494) c2497trl c2497trr
noncomputable def c2497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 119658200545) c2497tl c2497tr
noncomputable def c2497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3c2e03c00038000), (unpackWindows 9 3 5 0x6d9ddef60dec00db3b4ded802b00028000), c2497t⟩
theorem c2497tll_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497tll.values = true := by
  decide +kernel
theorem c2497tlr_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497tlr.values = true := by
  decide +kernel
theorem c2497tl_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2497tll c2497tlr (by decide +kernel) c2497tll_closed c2497tlr_closed
theorem c2497trl_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497trl.values = true := by
  decide +kernel
theorem c2497trr_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497trr.values = true := by
  decide +kernel
theorem c2497tr_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3830471292494) c2497trl c2497trr (by decide +kernel) c2497trl_closed c2497trr_closed
theorem c2497t_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 119658200545) c2497tl c2497tr (by decide +kernel) c2497tl_closed c2497tr_closed
noncomputable def c2497 : VerifiedNonhalting4 := ⟨c2497M,
  GhostNGram.check_neverHalts c2497M c2497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2497t_closed)⟩
noncomputable def c2498M : Machine 4 := unpackMachine4 7817517217
noncomputable def c2498tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd303c40cf1333c4c031000c03330cccc000f1
noncomputable def c2498tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cf00c0c3303ccc0c330ecc0c8300ecc03b330e
noncomputable def c2498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c2498tl c2498tr
noncomputable def c2498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2498t⟩
theorem c2498tl_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tl.values = true := by
  decide +kernel
theorem c2498tr_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tr.values = true := by
  decide +kernel
theorem c2498t_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c2498tl c2498tr (by decide +kernel) c2498tl_closed c2498tr_closed
noncomputable def c2498 : VerifiedNonhalting4 := ⟨c2498M,
  GhostNGram.check_neverHalts c2498M c2498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2498t_closed)⟩
noncomputable def c2499M : Machine 4 := unpackMachine4 7881517217
noncomputable def c2499tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1aa00f055d0000000ca040001e17715d6a8001fb0405600002810000000060000280f0bb0d53a03c2f429da0000281
noncomputable def c2499tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x10785e6e81ac00f09aad6b003c26a8002800060ed6a8785ddd4ac28000382ed0a0000e0b54e8000a1e
noncomputable def c2499tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3687767278941) c2499tll c2499tlr
noncomputable def c2499trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd1e0ac530158001e05e9da000781700010bcf48f5ad1e17a4e06b403c293b5ad00f0a4e0034785e93800042ee403
noncomputable def c2499trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd6b50bcf58f5ad1e13d6306b50bcf58c00d1e13d63d6b4782b14c1ad42eec53d6b50bbb14c1ad1e13d63
noncomputable def c2499tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 115190312019) c2499trl c2499trr
noncomputable def c2499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3688334719418) c2499tl c2499tr
noncomputable def c2499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3c2e03c00038000), (unpackWindows 9 3 5 0x6a9dd6b40d6800d53b4d6a802b00028000), c2499t⟩
theorem c2499tll_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499tll.values = true := by
  decide +kernel
theorem c2499tlr_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499tlr.values = true := by
  decide +kernel
theorem c2499tl_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3687767278941) c2499tll c2499tlr (by decide +kernel) c2499tll_closed c2499tlr_closed
theorem c2499trl_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499trl.values = true := by
  decide +kernel
theorem c2499trr_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499trr.values = true := by
  decide +kernel
theorem c2499tr_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 115190312019) c2499trl c2499trr (by decide +kernel) c2499trl_closed c2499trr_closed
theorem c2499t_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3688334719418) c2499tl c2499tr (by decide +kernel) c2499tl_closed c2499tr_closed
noncomputable def c2499 : VerifiedNonhalting4 := ⟨c2499M,
  GhostNGram.check_neverHalts c2499M c2499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2499t_closed)⟩
noncomputable def c2500M : Machine 4 := unpackMachine4 7945517217
noncomputable def c2500tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330f2ccccb3f32cc0c800f1033373c3230cc4c031330c43330000c00c300fcc0cf31
noncomputable def c2500tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf3333cc3cf03c3c0c0f00c3cc0cf0330c03030030c300eccfcb3ff20f038000f
noncomputable def c2500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c2500tl c2500tr
noncomputable def c2500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2500t⟩
theorem c2500tl_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500tl.values = true := by
  decide +kernel
theorem c2500tr_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500tr.values = true := by
  decide +kernel
theorem c2500t_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c2500tl c2500tr (by decide +kernel) c2500tl_closed c2500tr_closed
noncomputable def c2500 : VerifiedNonhalting4 := ⟨c2500M,
  GhostNGram.check_neverHalts c2500M c2500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2500t_closed)⟩
noncomputable def c2501M : Machine 4 := unpackMachine4 8073517217
noncomputable def c2501tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0cb3c3233cc400f103334c031330c43330000c00c300fcc0c331
noncomputable def c2501tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf00c0cc0cf3333f3ff20c03b3cf2cfccb30f2ccfc83c0e
noncomputable def c2501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c2501tl c2501tr
noncomputable def c2501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2501t⟩
theorem c2501tl_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501tl.values = true := by
  decide +kernel
theorem c2501tr_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501tr.values = true := by
  decide +kernel
theorem c2501t_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c2501tl c2501tr (by decide +kernel) c2501tl_closed c2501tr_closed
noncomputable def c2501 : VerifiedNonhalting4 := ⟨c2501M,
  GhostNGram.check_neverHalts c2501M c2501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2501t_closed)⟩
noncomputable def c2502M : Machine 4 := unpackMachine4 8137517217
noncomputable def c2502tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c73f30000c73330000c003300ccc03f30
noncomputable def c2502tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc40cf1333c400f1330c4c33133cc4c0f1
noncomputable def c2502tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c2502tlll c2502tllr
noncomputable def c2502tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc83c32cf0c8303230f34cfcdcc0c80ccd33c34c0cd33034000d300340c0d30c34cccd
noncomputable def c2502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c2502tll c2502tlr
noncomputable def c2502trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03b3ff20c03b3cf20fccb3f32cc3cb33f2
noncomputable def c2502trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3b30cecf3383f0ecf038330eccc3b3f0e
noncomputable def c2502trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c2502trll c2502trlr
noncomputable def c2502trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f3ccccf30f3cc0cfcfc0c00cf0333f330300c0c33030f00c00030c00f3003cf00c3f03
noncomputable def c2502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c2502trl c2502trr
noncomputable def c2502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c2502tl c2502tr
noncomputable def c2502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2502t⟩
theorem c2502tlll_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502tlll.values = true := by
  decide +kernel
theorem c2502tllr_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502tllr.values = true := by
  decide +kernel
theorem c2502tll_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c2502tlll c2502tllr (by decide +kernel) c2502tlll_closed c2502tllr_closed
theorem c2502tlr_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502tlr.values = true := by
  decide +kernel
theorem c2502tl_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c2502tll c2502tlr (by decide +kernel) c2502tll_closed c2502tlr_closed
theorem c2502trll_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502trll.values = true := by
  decide +kernel
theorem c2502trlr_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502trlr.values = true := by
  decide +kernel
theorem c2502trl_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c2502trll c2502trlr (by decide +kernel) c2502trll_closed c2502trlr_closed
theorem c2502trr_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502trr.values = true := by
  decide +kernel
theorem c2502tr_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c2502trl c2502trr (by decide +kernel) c2502trl_closed c2502trr_closed
theorem c2502t_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c2502tl c2502tr (by decide +kernel) c2502tl_closed c2502tr_closed
noncomputable def c2502 : VerifiedNonhalting4 := ⟨c2502M,
  GhostNGram.check_neverHalts c2502M c2502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2502t_closed)⟩
noncomputable def c2503M : Machine 4 := unpackMachine4 8201517217
noncomputable def c2503tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccb3332030c80ccdcc0cb3c3233cc4cc3130cc43f30000c03330300c400f1
noncomputable def c2503tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3cc0cf0030c0cc33333c300e0f03b33f2cc3cb3cf2cffc80303
noncomputable def c2503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c2503tl c2503tr
noncomputable def c2503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2503t⟩
theorem c2503tl_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503tl.values = true := by
  decide +kernel
theorem c2503tr_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503tr.values = true := by
  decide +kernel
theorem c2503t_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c2503tl c2503tr (by decide +kernel) c2503tl_closed c2503tr_closed
noncomputable def c2503 : VerifiedNonhalting4 := ⟨c2503M,
  GhostNGram.check_neverHalts c2503M c2503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2503t_closed)⟩
noncomputable def c2504M : Machine 4 := unpackMachine4 8265517217
noncomputable def c2504tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33332cfccb3032003c40ccdcf0c8cc3130cc43f30000c03330300c4cf31
noncomputable def c2504tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf00c0cc0cf3333c3c0e0000f3ff2cf3cb33f20c0380c03
noncomputable def c2504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2504tl c2504tr
noncomputable def c2504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2504t⟩
theorem c2504tl_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504tl.values = true := by
  decide +kernel
theorem c2504tr_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504tr.values = true := by
  decide +kernel
theorem c2504t_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2504tl c2504tr (by decide +kernel) c2504tl_closed c2504tr_closed
noncomputable def c2504 : VerifiedNonhalting4 := ⟨c2504M,
  GhostNGram.check_neverHalts c2504M c2504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2504t_closed)⟩
noncomputable def c2505M : Machine 4 := unpackMachine4 8393517217
noncomputable def c2505t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3033c033303ccf303200f340fcd0c03800f10ffc0c0310f3c000300ccc030f00cfc00ccd
noncomputable def c2505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2505t⟩
theorem c2505t_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505t.values = true := by
  decide +kernel
noncomputable def c2505 : VerifiedNonhalting4 := ⟨c2505M,
  GhostNGram.check_neverHalts c2505M c2505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2505t_closed)⟩
noncomputable def c2506M : Machine 4 := unpackMachine4 8457517217
noncomputable def c2506tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4c54001f2e6f150007cb9001277562c531b9dd58b1bc6e77562c559900002810000000ca062ac80eeac80000000060000280eeaa801540000a040001dd5615
noncomputable def c2506tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x262eab2eae378baacbab0000eab120c05500077175664001dc5e2ac800091e026203b955b3228000382bc547755994aa28000382000a000143a37880ee556
noncomputable def c2506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311338485349) c2506tl c2506tr
noncomputable def c2506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3baa03b80038000), (unpackWindows 12 3 5 0x8ab378dd31bab328de204c6f15262a015400240028000), c2506t⟩
theorem c2506tl_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506tl.values = true := by
  decide +kernel
theorem c2506tr_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506tr.values = true := by
  decide +kernel
theorem c2506t_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311338485349) c2506tl c2506tr (by decide +kernel) c2506tl_closed c2506tr_closed
noncomputable def c2506 : VerifiedNonhalting4 := ⟨c2506M,
  GhostNGram.check_neverHalts c2506M c2506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2506t_closed)⟩
noncomputable def c2507M : Machine 4 := unpackMachine4 8777517217
noncomputable def c2507tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd303c40cf1333c4c031000c03330cccc000f1
noncomputable def c2507tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cf00ccc3333ccccc330ecc0c8300ecc03b330e
noncomputable def c2507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c2507tl c2507tr
noncomputable def c2507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2507t⟩
theorem c2507tl_closed : every (GhostNGram.checkLocal c2507M c2507S 2) c2507tl.values = true := by
  decide +kernel
theorem c2507tr_closed : every (GhostNGram.checkLocal c2507M c2507S 2) c2507tr.values = true := by
  decide +kernel
theorem c2507t_closed : every (GhostNGram.checkLocal c2507M c2507S 2) c2507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c2507tl c2507tr (by decide +kernel) c2507tl_closed c2507tr_closed
noncomputable def c2507 : VerifiedNonhalting4 := ⟨c2507M,
  GhostNGram.check_neverHalts c2507M c2507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2507t_closed)⟩
noncomputable def c2508M : Machine 4 := unpackMachine4 8841517217
noncomputable def c2508t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33033c033303fc8300e00fcc0ccdcc0c8c031000c03330003c40cf2
noncomputable def c2508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2508t⟩
theorem c2508t_closed : every (GhostNGram.checkLocal c2508M c2508S 2) c2508t.values = true := by
  decide +kernel
noncomputable def c2508 : VerifiedNonhalting4 := ⟨c2508M,
  GhostNGram.check_neverHalts c2508M c2508S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2508t_closed)⟩
noncomputable def c2509M : Machine 4 := unpackMachine4 8905517217
noncomputable def c2509t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccc0cf00ccc0cf300fcc0ccdcc0c8c031000c03330003c4300e
noncomputable def c2509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2509t⟩
theorem c2509t_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509t.values = true := by
  decide +kernel
noncomputable def c2509 : VerifiedNonhalting4 := ⟨c2509M,
  GhostNGram.check_neverHalts c2509M c2509S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2509t_closed)⟩
noncomputable def c2510M : Machine 4 := unpackMachine4 7689533377
noncomputable def c2510tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c33f0c3fc0c0cf030f30fcc033000c0c30ccc0cf0
noncomputable def c2510tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc703d33c7cf10fc733103c70313f300310cc70f1
noncomputable def c2510tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2510tll c2510tlr
noncomputable def c2510trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00e3cc8cf23fc83fdcff4cfd03f70fdf3f4c32
noncomputable def c2510trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3cfce033f0cf3c3bf0ef03830ecc38cce
noncomputable def c2510tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2510trl c2510trr
noncomputable def c2510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c2510tl c2510tr
noncomputable def c2510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2510t⟩
theorem c2510tll_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tll.values = true := by
  decide +kernel
theorem c2510tlr_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tlr.values = true := by
  decide +kernel
theorem c2510tl_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2510tll c2510tlr (by decide +kernel) c2510tll_closed c2510tlr_closed
theorem c2510trl_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510trl.values = true := by
  decide +kernel
theorem c2510trr_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510trr.values = true := by
  decide +kernel
theorem c2510tr_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2510trl c2510trr (by decide +kernel) c2510trl_closed c2510trr_closed
theorem c2510t_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c2510tl c2510tr (by decide +kernel) c2510tl_closed c2510tr_closed
noncomputable def c2510 : VerifiedNonhalting4 := ⟨c2510M,
  GhostNGram.check_neverHalts c2510M c2510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2510t_closed)⟩
noncomputable def c2511M : Machine 4 := unpackMachine4 7689533397
noncomputable def c2511tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33032cf0c800f130cc4cf31033f43f0c300c43f30000c033300cc30cc31
noncomputable def c2511tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf0303cc0cf3333f3ff20c03b3cf2cfccb30f2ccfc83c0e
noncomputable def c2511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c2511tl c2511tr
noncomputable def c2511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2511t⟩
theorem c2511tl_closed : every (GhostNGram.checkLocal c2511M c2511S 2) c2511tl.values = true := by
  decide +kernel
theorem c2511tr_closed : every (GhostNGram.checkLocal c2511M c2511S 2) c2511tr.values = true := by
  decide +kernel
theorem c2511t_closed : every (GhostNGram.checkLocal c2511M c2511S 2) c2511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c2511tl c2511tr (by decide +kernel) c2511tl_closed c2511tr_closed
noncomputable def c2511 : VerifiedNonhalting4 := ⟨c2511M,
  GhostNGram.check_neverHalts c2511M c2511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2511t_closed)⟩
noncomputable def c2512M : Machine 4 := unpackMachine4 7689533577
noncomputable def c2512tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf3f3c3fc0c3cf0f0f30fcc033000c0c30ccc0cf0
noncomputable def c2512tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf733dcfc403dc0f70f133c73313ff303103c7cf1
noncomputable def c2512tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2512tll c2512tlr
noncomputable def c2512trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf038f0e33c8ff2303b3fd30cbcfdc3f4cfd0ff4f32
noncomputable def c2512trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3cfce033f0cff3383ce033b0ce333b3ce
noncomputable def c2512tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c2512trl c2512trr
noncomputable def c2512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2512tl c2512tr
noncomputable def c2512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2512t⟩
theorem c2512tll_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tll.values = true := by
  decide +kernel
theorem c2512tlr_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tlr.values = true := by
  decide +kernel
theorem c2512tl_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2512tll c2512tlr (by decide +kernel) c2512tll_closed c2512tlr_closed
theorem c2512trl_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512trl.values = true := by
  decide +kernel
theorem c2512trr_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512trr.values = true := by
  decide +kernel
theorem c2512tr_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c2512trl c2512trr (by decide +kernel) c2512trl_closed c2512trr_closed
theorem c2512t_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2512tl c2512tr (by decide +kernel) c2512tl_closed c2512tr_closed
noncomputable def c2512 : VerifiedNonhalting4 := ⟨c2512M,
  GhostNGram.check_neverHalts c2512M c2512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2512t_closed)⟩
noncomputable def c2513M : Machine 4 := unpackMachine4 7689533597
noncomputable def c2513tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c4c031003c4c0f1cccc0333c000c003300ccc3333c
noncomputable def c2513tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333f330e3033c0ccf0c03b300e033f4ccfdcc0c8330e
noncomputable def c2513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2513tl c2513tr
noncomputable def c2513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2513t⟩
theorem c2513tl_closed : every (GhostNGram.checkLocal c2513M c2513S 2) c2513tl.values = true := by
  decide +kernel
theorem c2513tr_closed : every (GhostNGram.checkLocal c2513M c2513S 2) c2513tr.values = true := by
  decide +kernel
theorem c2513t_closed : every (GhostNGram.checkLocal c2513M c2513S 2) c2513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2513tl c2513tr (by decide +kernel) c2513tl_closed c2513tr_closed
noncomputable def c2513 : VerifiedNonhalting4 := ⟨c2513M,
  GhostNGram.check_neverHalts c2513M c2513S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2513t_closed)⟩
noncomputable def c2514M : Machine 4 := unpackMachine4 7689541217
noncomputable def c2514tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf400f13c3c7f0f1fccc0c031000c033303ccc3c031
noncomputable def c2514tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033c300efc038c0cf3f3f7fcfdfccf40cfd0f3f73032
noncomputable def c2514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c2514tl c2514tr
noncomputable def c2514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c2514t⟩
theorem c2514tl_closed : every (GhostNGram.checkLocal c2514M c2514S 2) c2514tl.values = true := by
  decide +kernel
theorem c2514tr_closed : every (GhostNGram.checkLocal c2514M c2514S 2) c2514tr.values = true := by
  decide +kernel
theorem c2514t_closed : every (GhostNGram.checkLocal c2514M c2514S 2) c2514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c2514tl c2514tr (by decide +kernel) c2514tl_closed c2514tr_closed
noncomputable def c2514 : VerifiedNonhalting4 := ⟨c2514M,
  GhostNGram.check_neverHalts c2514M c2514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2514t_closed)⟩
noncomputable def c2515M : Machine 4 := unpackMachine4 7689549217
noncomputable def c2515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f733d03f73f133c7cf1c0f40f1c0c73313cc00300cc3330fcc30f1
noncomputable def c2515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3cfcefc38cce033fc0e3fc8c0e3ccbcfdcff4c3233c8f0e
noncomputable def c2515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2515tl c2515tr
noncomputable def c2515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2515t⟩
theorem c2515tl_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515tl.values = true := by
  decide +kernel
theorem c2515tr_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515tr.values = true := by
  decide +kernel
theorem c2515t_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2515tl c2515tr (by decide +kernel) c2515tl_closed c2515tr_closed
noncomputable def c2515 : VerifiedNonhalting4 := ⟨c2515M,
  GhostNGram.check_neverHalts c2515M c2515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2515t_closed)⟩
noncomputable def c2516M : Machine 4 := unpackMachine4 7689557237
noncomputable def c2516tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f1033c4cc0c300c400f10ccc33330000c00330c0cc00c0c
noncomputable def c2516tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033f330e0cc3f330f0c03b300e033f4ccfdcc0c8330e
noncomputable def c2516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2516tl c2516tr
noncomputable def c2516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2516t⟩
theorem c2516tl_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516tl.values = true := by
  decide +kernel
theorem c2516tr_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516tr.values = true := by
  decide +kernel
theorem c2516t_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2516tl c2516tr (by decide +kernel) c2516tl_closed c2516tr_closed
noncomputable def c2516 : VerifiedNonhalting4 := ⟨c2516M,
  GhostNGram.check_neverHalts c2516M c2516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2516t_closed)⟩
noncomputable def c2517M : Machine 4 := unpackMachine4 7689557337
noncomputable def c2517tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c32cccc80cfd33cc400f1cc0c8c031330c43f30000c0333003030c331
noncomputable def c2517tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf0fc3cc0cf3333c300e0f03b33f2cc3cb3cf2cffc8330f
noncomputable def c2517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c2517tl c2517tr
noncomputable def c2517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2517t⟩
theorem c2517tl_closed : every (GhostNGram.checkLocal c2517M c2517S 2) c2517tl.values = true := by
  decide +kernel
theorem c2517tr_closed : every (GhostNGram.checkLocal c2517M c2517S 2) c2517tr.values = true := by
  decide +kernel
theorem c2517t_closed : every (GhostNGram.checkLocal c2517M c2517S 2) c2517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c2517tl c2517tr (by decide +kernel) c2517tl_closed c2517tr_closed
noncomputable def c2517 : VerifiedNonhalting4 := ⟨c2517M,
  GhostNGram.check_neverHalts c2517M c2517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2517t_closed)⟩
noncomputable def c2518M : Machine 4 := unpackMachine4 7689557357
noncomputable def c2518tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a3a7fcb363b6e9ff2cd80151f92a9111db7e4aa44b76df92a91000049b2714000a03cb28000049b21800000000060000029b21800000a6c9c500001e4aa44
noncomputable def c2518tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x36432810000d938a06ddb49b277401500000a040000003281b76ca6c9dd005449b2774edbbffcb36005429b2774476ca6c9dd11db49b2774
noncomputable def c2518tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 725580983512) c2518tlll c2518tllr
noncomputable def c2518tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x476d2537b26ddb494dec9476dffcbaa6ddb7ff2ea901512537b26ddb00f2ea9476c7fcbaa4002c954da100007966254002b64eda1476c03cbaa6ddb1ff2ea9
noncomputable def c2518tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa828000382000a00010380547e598f5476df9663d6ddb7e598f5edbad93b764a8ec954dd9476cd937b26ddb364dec92a3ad93b767b6ec954dd9
noncomputable def c2518tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22605520585) c2518tlrl c2518tlrr
noncomputable def c2518tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 76890753) c2518tll c2518tlr
noncomputable def c2518trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x176a6c9ae91dda9b26ba2a3b26cacdbb6ec9b2b36000aa6c9aebb6efe4ab362a3aa6cacdbb6e9e4ab36000b26c9038a8e9e4ab362a3bf92acdbb6ea9b2b36
noncomputable def c2518trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5d9e4a6d247767929b4bb6e9ffffcaedbbfffff280029e4a6d2b77726c9aebb6e8007fca000b26c9ae805dc9b26ba477726c9aebb6e80fffca
noncomputable def c2518trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3151878629050) c2518trll c2518trlr
noncomputable def c2518trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a23ffc959fb68fff2567002203c959ca889ff2567eda27fc959c05400079170001253645d1ddfe4a6d2000bf929b4805dfe4a6d2b777f929b48000364d917
noncomputable def c2518trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x11db7fff977b76dfffe5deddb00ff977476c7ffe5deddb1fff9772a3ad9365bfb6eb64d96f2a3b25365bfb6ec94d96f000ad9365bd1db00ff977
noncomputable def c2518trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 747952495) c2518trrl c2518trrr
noncomputable def c2518tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3151866668754) c2518trl c2518trr
noncomputable def c2518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 714810382) c2518tl c2518tr
noncomputable def c2518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x3fff9fff01ffffc8ff949b2536403c9b26c94dfc9479280038000), (unpackWindows 7 3 5 0x1db74a8edbb6476c02a00028000), c2518t⟩
theorem c2518tlll_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tlll.values = true := by
  decide +kernel
theorem c2518tllr_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tllr.values = true := by
  decide +kernel
theorem c2518tll_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 725580983512) c2518tlll c2518tllr (by decide +kernel) c2518tlll_closed c2518tllr_closed
theorem c2518tlrl_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tlrl.values = true := by
  decide +kernel
theorem c2518tlrr_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tlrr.values = true := by
  decide +kernel
theorem c2518tlr_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22605520585) c2518tlrl c2518tlrr (by decide +kernel) c2518tlrl_closed c2518tlrr_closed
theorem c2518tl_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 76890753) c2518tll c2518tlr (by decide +kernel) c2518tll_closed c2518tlr_closed
theorem c2518trll_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518trll.values = true := by
  decide +kernel
theorem c2518trlr_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518trlr.values = true := by
  decide +kernel
theorem c2518trl_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3151878629050) c2518trll c2518trlr (by decide +kernel) c2518trll_closed c2518trlr_closed
theorem c2518trrl_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518trrl.values = true := by
  decide +kernel
theorem c2518trrr_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518trrr.values = true := by
  decide +kernel
theorem c2518trr_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 747952495) c2518trrl c2518trrr (by decide +kernel) c2518trrl_closed c2518trrr_closed
theorem c2518tr_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3151866668754) c2518trl c2518trr (by decide +kernel) c2518trl_closed c2518trr_closed
theorem c2518t_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 714810382) c2518tl c2518tr (by decide +kernel) c2518tl_closed c2518tr_closed
noncomputable def c2518 : VerifiedNonhalting4 := ⟨c2518M,
  GhostNGram.check_neverHalts c2518M c2518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2518t_closed)⟩
noncomputable def c2519M : Machine 4 := unpackMachine4 7689557437
noncomputable def c2519t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033f30320c038330f300c400f1000c03330030f00cfd
noncomputable def c2519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c2519t⟩
theorem c2519t_closed : every (GhostNGram.checkLocal c2519M c2519S 2) c2519t.values = true := by
  decide +kernel
noncomputable def c2519 : VerifiedNonhalting4 := ⟨c2519M,
  GhostNGram.check_neverHalts c2519M c2519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2519t_closed)⟩
noncomputable def c2520M : Machine 4 := unpackMachine4 7689557477
noncomputable def c2520tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c40cfd003c4c0f1033c40c3c330f03330000c00330cccc0c031
noncomputable def c2520tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333ccccf0cc3f330f3033f300e0cc3b3332cc0c833320c03b330e
noncomputable def c2520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c2520tl c2520tr
noncomputable def c2520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2520t⟩
theorem c2520tl_closed : every (GhostNGram.checkLocal c2520M c2520S 2) c2520tl.values = true := by
  decide +kernel
theorem c2520tr_closed : every (GhostNGram.checkLocal c2520M c2520S 2) c2520tr.values = true := by
  decide +kernel
theorem c2520t_closed : every (GhostNGram.checkLocal c2520M c2520S 2) c2520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c2520tl c2520tr (by decide +kernel) c2520tl_closed c2520tr_closed
noncomputable def c2520 : VerifiedNonhalting4 := ⟨c2520M,
  GhostNGram.check_neverHalts c2520M c2520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2520t_closed)⟩
noncomputable def c2521M : Machine 4 := unpackMachine4 7689557557
noncomputable def c2521tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c32cccc80cfd33cc400f1cc0c8c031330c43f30000c03330030f0c331
noncomputable def c2521tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf0fc3cc0cf3333c300e0f03b33f2cc3cb3cf2cffc8330f
noncomputable def c2521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c2521tl c2521tr
noncomputable def c2521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2521t⟩
theorem c2521tl_closed : every (GhostNGram.checkLocal c2521M c2521S 2) c2521tl.values = true := by
  decide +kernel
theorem c2521tr_closed : every (GhostNGram.checkLocal c2521M c2521S 2) c2521tr.values = true := by
  decide +kernel
theorem c2521t_closed : every (GhostNGram.checkLocal c2521M c2521S 2) c2521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c2521tl c2521tr (by decide +kernel) c2521tl_closed c2521tr_closed
noncomputable def c2521 : VerifiedNonhalting4 := ⟨c2521M,
  GhostNGram.check_neverHalts c2521M c2521S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2521t_closed)⟩
noncomputable def c2522M : Machine 4 := unpackMachine4 7689573217
noncomputable def c2522tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f4c031003c40ff10cfc00ff0000c0333000fc03ff0
noncomputable def c2522tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cf0c03833ce0ff38cffd333f4c3fd03ff73032
noncomputable def c2522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c2522tl c2522tr
noncomputable def c2522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2522t⟩
theorem c2522tl_closed : every (GhostNGram.checkLocal c2522M c2522S 2) c2522tl.values = true := by
  decide +kernel
theorem c2522tr_closed : every (GhostNGram.checkLocal c2522M c2522S 2) c2522tr.values = true := by
  decide +kernel
theorem c2522t_closed : every (GhostNGram.checkLocal c2522M c2522S 2) c2522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c2522tl c2522tr (by decide +kernel) c2522tl_closed c2522tr_closed
noncomputable def c2522 : VerifiedNonhalting4 := ⟨c2522M,
  GhostNGram.check_neverHalts c2522M c2522S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2522t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c2523M : Machine 4 := unpackMachine4 7689581217
noncomputable def c2523tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c733103c70f13cc3f3000c0330ccc3031
noncomputable def c2523tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdccf40fdc3f7ff10fc73f13fc703d
noncomputable def c2523tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2523tll c2523tlr
noncomputable def c2523trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf038cf23fc8c0efff4c320ff73fd3ff4f32
noncomputable def c2523trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3cfcefc38ccef33bfce
noncomputable def c2523tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2523trl c2523trr
noncomputable def c2523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2523tl c2523tr
noncomputable def c2523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2523t⟩
theorem c2523tll_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523tll.values = true := by
  decide +kernel
theorem c2523tlr_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523tlr.values = true := by
  decide +kernel
theorem c2523tl_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2523tll c2523tlr (by decide +kernel) c2523tll_closed c2523tlr_closed
theorem c2523trl_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523trl.values = true := by
  decide +kernel
theorem c2523trr_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523trr.values = true := by
  decide +kernel
theorem c2523tr_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2523trl c2523trr (by decide +kernel) c2523trl_closed c2523trr_closed
theorem c2523t_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2523tl c2523tr (by decide +kernel) c2523tl_closed c2523tr_closed
noncomputable def c2523 : VerifiedNonhalting4 := ⟨c2523M,
  GhostNGram.check_neverHalts c2523M c2523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2523t_closed)⟩
noncomputable def c2524M : Machine 4 := unpackMachine4 7817589217
noncomputable def c2524t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc33033c0ff2cc0c803f20c0380cfd00ff4c031000c03330003c40ffd
noncomputable def c2524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2524t⟩
theorem c2524t_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524t.values = true := by
  decide +kernel
noncomputable def c2524 : VerifiedNonhalting4 := ⟨c2524M,
  GhostNGram.check_neverHalts c2524M c2524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2524t_closed)⟩
noncomputable def c2525M : Machine 4 := unpackMachine4 7881589217
noncomputable def c2525t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0cc0cf00fc8300e00f3800fd033f4c031000c03330003c73032
noncomputable def c2525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c2525t⟩
theorem c2525t_closed : every (GhostNGram.checkLocal c2525M c2525S 2) c2525t.values = true := by
  decide +kernel
noncomputable def c2525 : VerifiedNonhalting4 := ⟨c2525M,
  GhostNGram.check_neverHalts c2525M c2525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2525t_closed)⟩
noncomputable def c2526M : Machine 4 := unpackMachine4 7945589217
noncomputable def c2526tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1333c4c031003c4c0f103cc03f30000c03330cccc33f30
noncomputable def c2526tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330320c3c8ccfd30ff4cffd33cf4c0fd33fc4c03d30cf40cfd
noncomputable def c2526tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c2526tll c2526tlr
noncomputable def c2526trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330eccc3b3ff20c03b300e0cfcb33f20f3cb3cf200fc83ff2
noncomputable def c2526trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf33f3cc0cf00f3cc3cfccf3b3fcecfc3b30cecf3380fc3
noncomputable def c2526tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c2526trl c2526trr
noncomputable def c2526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2526tl c2526tr
noncomputable def c2526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2526t⟩
theorem c2526tll_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tll.values = true := by
  decide +kernel
theorem c2526tlr_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tlr.values = true := by
  decide +kernel
theorem c2526tl_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c2526tll c2526tlr (by decide +kernel) c2526tll_closed c2526tlr_closed
theorem c2526trl_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526trl.values = true := by
  decide +kernel
theorem c2526trr_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526trr.values = true := by
  decide +kernel
theorem c2526tr_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c2526trl c2526trr (by decide +kernel) c2526trl_closed c2526trr_closed
theorem c2526t_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2526tl c2526tr (by decide +kernel) c2526tl_closed c2526tr_closed
noncomputable def c2526 : VerifiedNonhalting4 := ⟨c2526M,
  GhostNGram.check_neverHalts c2526M c2526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2526t_closed)⟩
noncomputable def c2527M : Machine 4 := unpackMachine4 8073589217
noncomputable def c2527tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1333c4c031003c4c0f103cc03f30000c03330cccc33f30
noncomputable def c2527tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330320c3c8ccfd30ff4cffd33cf4c0fd33fc4c03d30cf40cfd
noncomputable def c2527tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c2527tll c2527tlr
noncomputable def c2527trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330eccc3b3ff20c03b300e0cfcb33f20f3cb3cf200fc83ff2
noncomputable def c2527trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf33f3cc0cf00f3cc3cfccf3b3fcecfc3b30cecf3380fc3
noncomputable def c2527tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c2527trl c2527trr
noncomputable def c2527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2527tl c2527tr
noncomputable def c2527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2527t⟩
theorem c2527tll_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527tll.values = true := by
  decide +kernel
theorem c2527tlr_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527tlr.values = true := by
  decide +kernel
theorem c2527tl_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c2527tll c2527tlr (by decide +kernel) c2527tll_closed c2527tlr_closed
theorem c2527trl_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527trl.values = true := by
  decide +kernel
theorem c2527trr_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527trr.values = true := by
  decide +kernel
theorem c2527tr_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c2527trl c2527trr (by decide +kernel) c2527trl_closed c2527trr_closed
theorem c2527t_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2527tl c2527tr (by decide +kernel) c2527tl_closed c2527tr_closed
noncomputable def c2527 : VerifiedNonhalting4 := ⟨c2527M,
  GhostNGram.check_neverHalts c2527M c2527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2527t_closed)⟩
noncomputable def c2528M : Machine 4 := unpackMachine4 8137589217
noncomputable def c2528tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4ccf103cc400f1303c43f30cfcc33330000c0333003cc0c031
noncomputable def c2528tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330320c3c8ccfd30ff4cffd33cf4c0fd33fc4c03d30cf40cfd
noncomputable def c2528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c2528tll c2528tlr
noncomputable def c2528trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330eccc3b3ff20c03b300e0cfcb33f20f3cb3cf200fc83ff2
noncomputable def c2528trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf33f3cc0cf00f3cc3cfccf3b3fcecfc3b30cecf3380fc3
noncomputable def c2528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c2528trl c2528trr
noncomputable def c2528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2528tl c2528tr
noncomputable def c2528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2528t⟩
theorem c2528tll_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528tll.values = true := by
  decide +kernel
theorem c2528tlr_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528tlr.values = true := by
  decide +kernel
theorem c2528tl_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c2528tll c2528tlr (by decide +kernel) c2528tll_closed c2528tlr_closed
theorem c2528trl_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528trl.values = true := by
  decide +kernel
theorem c2528trr_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528trr.values = true := by
  decide +kernel
theorem c2528tr_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c2528trl c2528trr (by decide +kernel) c2528trl_closed c2528trr_closed
theorem c2528t_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2528tl c2528tr (by decide +kernel) c2528tl_closed c2528tr_closed
noncomputable def c2528 : VerifiedNonhalting4 := ⟨c2528M,
  GhostNGram.check_neverHalts c2528M c2528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2528t_closed)⟩
noncomputable def c2529M : Machine 4 := unpackMachine4 8201589217
noncomputable def c2529t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc33033c300e03cc803f20330c0cfdcc0c8c031000c03330003c40332
noncomputable def c2529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2529t⟩
theorem c2529t_closed : every (GhostNGram.checkLocal c2529M c2529S 2) c2529t.values = true := by
  decide +kernel
noncomputable def c2529 : VerifiedNonhalting4 := ⟨c2529M,
  GhostNGram.check_neverHalts c2529M c2529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2529t_closed)⟩
noncomputable def c2530M : Machine 4 := unpackMachine4 8265589217
noncomputable def c2530tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfccb30f2cf0c80cfdcc0cb333233cc4cc3130cc43f30000c03330300c400f1
noncomputable def c2530tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3cc0cf03c0c0fc33333c3c0e0000f3ff200fcb33f20c0380c03
noncomputable def c2530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c2530tl c2530tr
noncomputable def c2530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2530t⟩
theorem c2530tl_closed : every (GhostNGram.checkLocal c2530M c2530S 2) c2530tl.values = true := by
  decide +kernel
theorem c2530tr_closed : every (GhostNGram.checkLocal c2530M c2530S 2) c2530tr.values = true := by
  decide +kernel
theorem c2530t_closed : every (GhostNGram.checkLocal c2530M c2530S 2) c2530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c2530tl c2530tr (by decide +kernel) c2530tl_closed c2530tr_closed
noncomputable def c2530 : VerifiedNonhalting4 := ⟨c2530M,
  GhostNGram.check_neverHalts c2530M c2530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2530t_closed)⟩
noncomputable def c2531M : Machine 4 := unpackMachine4 8457589217
noncomputable def c2531t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3033c0fce03fcc0ff2cc0c803f20c0380ffd00ff433fd003c400300ccc0c031033f43ffd
noncomputable def c2531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2531t⟩
theorem c2531t_closed : every (GhostNGram.checkLocal c2531M c2531S 2) c2531t.values = true := by
  decide +kernel
noncomputable def c2531 : VerifiedNonhalting4 := ⟨c2531M,
  GhostNGram.check_neverHalts c2531M c2531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2531t_closed)⟩
noncomputable def c2532M : Machine 4 := unpackMachine4 8521589217
noncomputable def c2532tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c4c3f1003c4c0f1033c43f30cfcc33330000c0333003cc0c031
noncomputable def c2532tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f2cc3c8c3fd33ff73032303f40cfd300f4c33d33cf4ccfd
noncomputable def c2532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c2532tll c2532tlr
noncomputable def c2532trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3b3f0ecc038330eccc383ff2cffc833f2cf3c803f2ccfc8300e
noncomputable def c2532trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf33f3cc0cf00f3cc3cf0ff3b3fcecf33833ceccf380ff3
noncomputable def c2532tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c2532trl c2532trr
noncomputable def c2532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c2532tl c2532tr
noncomputable def c2532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2532t⟩
theorem c2532tll_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532tll.values = true := by
  decide +kernel
theorem c2532tlr_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532tlr.values = true := by
  decide +kernel
theorem c2532tl_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c2532tll c2532tlr (by decide +kernel) c2532tll_closed c2532tlr_closed
theorem c2532trl_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532trl.values = true := by
  decide +kernel
theorem c2532trr_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532trr.values = true := by
  decide +kernel
theorem c2532tr_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c2532trl c2532trr (by decide +kernel) c2532trl_closed c2532trr_closed
theorem c2532t_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c2532tl c2532tr (by decide +kernel) c2532tl_closed c2532tr_closed
noncomputable def c2532 : VerifiedNonhalting4 := ⟨c2532M,
  GhostNGram.check_neverHalts c2532M c2532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2532t_closed)⟩
noncomputable def c2533M : Machine 4 := unpackMachine4 8713589217
noncomputable def c2533tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4ccf1300c400f1303c43f30cfcc33330000c0333003cc00ff0
noncomputable def c2533tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c830f2333f4c3fd33ff4cf3d303f4c03d03fc4cff130cf40cfd
noncomputable def c2533tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c2533tll c2533tlr
noncomputable def c2533trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc383f0e0c03b300e0cc3b33f20ffc803f20f3cb3cf20cfcb3ff2
noncomputable def c2533trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3ccfcf3033c03cf30f3c3fcecff3833cecc33b3cceccf380ff3
noncomputable def c2533tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c2533trl c2533trr
noncomputable def c2533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2533tl c2533tr
noncomputable def c2533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2533t⟩
theorem c2533tll_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tll.values = true := by
  decide +kernel
theorem c2533tlr_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tlr.values = true := by
  decide +kernel
theorem c2533tl_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c2533tll c2533tlr (by decide +kernel) c2533tll_closed c2533tlr_closed
theorem c2533trl_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533trl.values = true := by
  decide +kernel
theorem c2533trr_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533trr.values = true := by
  decide +kernel
theorem c2533tr_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c2533trl c2533trr (by decide +kernel) c2533trl_closed c2533trr_closed
theorem c2533t_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2533tl c2533tr (by decide +kernel) c2533tl_closed c2533tr_closed
noncomputable def c2533 : VerifiedNonhalting4 := ⟨c2533M,
  GhostNGram.check_neverHalts c2533M c2533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2533t_closed)⟩
noncomputable def c2534M : Machine 4 := unpackMachine4 8777589217
noncomputable def c2534tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c4c3f1003c4c0f1033c43f30cfcc33330000c0333003cc0c031
noncomputable def c2534tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cb30f230ff4cffdcc0c8c0fd033f4c33d33fc4c03d33cf4ccfd
noncomputable def c2534tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2534tll c2534tlr
noncomputable def c2534trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3b3f0ecc038330eccc383ff2cffc833f2cf3c803f2ccfc8300e
noncomputable def c2534trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf33f3cc0cf00f3cc3cf0ff3b3fcecf33833ceccf380ff3
noncomputable def c2534tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c2534trl c2534trr
noncomputable def c2534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c2534tl c2534tr
noncomputable def c2534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2534t⟩
theorem c2534tll_closed : every (GhostNGram.checkLocal c2534M c2534S 2) c2534tll.values = true := by
  decide +kernel
theorem c2534tlr_closed : every (GhostNGram.checkLocal c2534M c2534S 2) c2534tlr.values = true := by
  decide +kernel
theorem c2534tl_closed : every (GhostNGram.checkLocal c2534M c2534S 2) c2534tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2534tll c2534tlr (by decide +kernel) c2534tll_closed c2534tlr_closed
theorem c2534trl_closed : every (GhostNGram.checkLocal c2534M c2534S 2) c2534trl.values = true := by
  decide +kernel
theorem c2534trr_closed : every (GhostNGram.checkLocal c2534M c2534S 2) c2534trr.values = true := by
  decide +kernel
theorem c2534tr_closed : every (GhostNGram.checkLocal c2534M c2534S 2) c2534tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c2534trl c2534trr (by decide +kernel) c2534trl_closed c2534trr_closed
theorem c2534t_closed : every (GhostNGram.checkLocal c2534M c2534S 2) c2534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c2534tl c2534tr (by decide +kernel) c2534tl_closed c2534tr_closed
noncomputable def c2534 : VerifiedNonhalting4 := ⟨c2534M,
  GhostNGram.check_neverHalts c2534M c2534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2534t_closed)⟩
noncomputable def c2535M : Machine 4 := unpackMachine4 8841589217
noncomputable def c2535t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff33033c03f203fc8300e003c40cfd000c03330300c73032
noncomputable def c2535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2535t⟩
theorem c2535t_closed : every (GhostNGram.checkLocal c2535M c2535S 2) c2535t.values = true := by
  decide +kernel
noncomputable def c2535 : VerifiedNonhalting4 := ⟨c2535M,
  GhostNGram.check_neverHalts c2535M c2535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2535t_closed)⟩
noncomputable def c2536M : Machine 4 := unpackMachine4 8905589217
noncomputable def c2536t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033c03f20c0380ff3003c40cfd000c03330300c73032
noncomputable def c2536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2536t⟩
theorem c2536t_closed : every (GhostNGram.checkLocal c2536M c2536S 2) c2536t.values = true := by
  decide +kernel
noncomputable def c2536 : VerifiedNonhalting4 := ⟨c2536M,
  GhostNGram.check_neverHalts c2536M c2536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2536t_closed)⟩
noncomputable def c2537M : Machine 4 := unpackMachine4 7817597217
noncomputable def c2537t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033f30320c03803c3003c400fd000c03330300c40cfd
noncomputable def c2537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2537t⟩
theorem c2537t_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537t.values = true := by
  decide +kernel
noncomputable def c2537 : VerifiedNonhalting4 := ⟨c2537M,
  GhostNGram.check_neverHalts c2537M c2537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2537t_closed)⟩
noncomputable def c2538M : Machine 4 := unpackMachine4 7881597217
noncomputable def c2538tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x37428000382c624785dfb4ac28000382c62403c17771890007dc1022403c17751891e177ed0000785de565ba00002810000000ca0712d80f0bd00000000060000280f0bb001580000a051890007dc1
noncomputable def c2538tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x318c42efc4b02310bbf12d18c42efc4b4630782f12e5ba00078170010782f12f18c1e0bc4b00010bbd00d18c1e1793ec630785e4fb18c00f092ec4b6000287808c00f092e0010785e4f80560007817
noncomputable def c2538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090190) c2538tl c2538tr
noncomputable def c2538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3c2e03c00038000), (unpackWindows 11 3 5 0x1896f18c231802312dd31892312015800200028000), c2538t⟩
theorem c2538tl_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538tl.values = true := by
  decide +kernel
theorem c2538tr_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538tr.values = true := by
  decide +kernel
theorem c2538t_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090190) c2538tl c2538tr (by decide +kernel) c2538tl_closed c2538tr_closed
noncomputable def c2538 : VerifiedNonhalting4 := ⟨c2538M,
  GhostNGram.check_neverHalts c2538M c2538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2538t_closed)⟩
noncomputable def c2539M : Machine 4 := unpackMachine4 7945597217
noncomputable def c2539tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfd333f4c0f1033c4ccf1cccc0c031000c003300ccc000f1
noncomputable def c2539tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333f33c30033cc0cfccc3803c30c03b300e0cc3833c3
noncomputable def c2539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2539tl c2539tr
noncomputable def c2539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2539t⟩
theorem c2539tl_closed : every (GhostNGram.checkLocal c2539M c2539S 2) c2539tl.values = true := by
  decide +kernel
theorem c2539tr_closed : every (GhostNGram.checkLocal c2539M c2539S 2) c2539tr.values = true := by
  decide +kernel
theorem c2539t_closed : every (GhostNGram.checkLocal c2539M c2539S 2) c2539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2539tl c2539tr (by decide +kernel) c2539tl_closed c2539tr_closed
noncomputable def c2539 : VerifiedNonhalting4 := ⟨c2539M,
  GhostNGram.check_neverHalts c2539M c2539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2539t_closed)⟩
noncomputable def c2540M : Machine 4 := unpackMachine4 8137597217
noncomputable def c2540tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c4c3f1003c4c0f1033c4c03100cc73330000c0333003cc00f31
noncomputable def c2540tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c830f2333f4c3fd33ff4cf3d303f4c33d300f4033d03cf40cfd
noncomputable def c2540tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c2540tll c2540tlr
noncomputable def c2540trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf3b3fcecfc3b30cecf338330eccc38300e0cfc83ff2cc0383f0e
noncomputable def c2540trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf0ff0f3fc33033c03c30cf0c3cc3cc30c0cc3cf30f33c3
noncomputable def c2540tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12483) c2540trl c2540trr
noncomputable def c2540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c2540tl c2540tr
noncomputable def c2540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2540t⟩
theorem c2540tll_closed : every (GhostNGram.checkLocal c2540M c2540S 2) c2540tll.values = true := by
  decide +kernel
theorem c2540tlr_closed : every (GhostNGram.checkLocal c2540M c2540S 2) c2540tlr.values = true := by
  decide +kernel
theorem c2540tl_closed : every (GhostNGram.checkLocal c2540M c2540S 2) c2540tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c2540tll c2540tlr (by decide +kernel) c2540tll_closed c2540tlr_closed
theorem c2540trl_closed : every (GhostNGram.checkLocal c2540M c2540S 2) c2540trl.values = true := by
  decide +kernel
theorem c2540trr_closed : every (GhostNGram.checkLocal c2540M c2540S 2) c2540trr.values = true := by
  decide +kernel
theorem c2540tr_closed : every (GhostNGram.checkLocal c2540M c2540S 2) c2540tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12483) c2540trl c2540trr (by decide +kernel) c2540trl_closed c2540trr_closed
theorem c2540t_closed : every (GhostNGram.checkLocal c2540M c2540S 2) c2540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c2540tl c2540tr (by decide +kernel) c2540tl_closed c2540tr_closed
noncomputable def c2540 : VerifiedNonhalting4 := ⟨c2540M,
  GhostNGram.check_neverHalts c2540M c2540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2540t_closed)⟩
noncomputable def c2541M : Machine 4 := unpackMachine4 8201597217
noncomputable def c2541t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cc0cf03cc8300e0330c0cfdcc0c8c031000c03330003c40332
noncomputable def c2541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c2541t⟩
theorem c2541t_closed : every (GhostNGram.checkLocal c2541M c2541S 2) c2541t.values = true := by
  decide +kernel
noncomputable def c2541 : VerifiedNonhalting4 := ⟨c2541M,
  GhostNGram.check_neverHalts c2541M c2541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2541t_closed)⟩
noncomputable def c2542M : Machine 4 := unpackMachine4 8265597217
noncomputable def c2542tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33332cfccb3032003c40cfdcf0c8cc3130cc43f30000c03330300c4cf31
noncomputable def c2542tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3cc0cf03c0c03c33333c3c0e0000f3ff2cf3cb33f20c0380c03
noncomputable def c2542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2542tl c2542tr
noncomputable def c2542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2542t⟩
theorem c2542tl_closed : every (GhostNGram.checkLocal c2542M c2542S 2) c2542tl.values = true := by
  decide +kernel
theorem c2542tr_closed : every (GhostNGram.checkLocal c2542M c2542S 2) c2542tr.values = true := by
  decide +kernel
theorem c2542t_closed : every (GhostNGram.checkLocal c2542M c2542S 2) c2542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2542tl c2542tr (by decide +kernel) c2542tl_closed c2542tr_closed
noncomputable def c2542 : VerifiedNonhalting4 := ⟨c2542M,
  GhostNGram.check_neverHalts c2542M c2542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2542t_closed)⟩
noncomputable def c2543M : Machine 4 := unpackMachine4 8521597217
noncomputable def c2543tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x37428000382ce64785dfb4ac28000382ce6403c17773990007dc1026403c17753991e177ed0000785de565ba00002810000000ca0732d80f0bd00000000060000280f0bb001580000a053990007dc1
noncomputable def c2543tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x339cc2efccb02730bbf32d39cc2efccb4e72782f32e5ba00078170012782f32f39c9e0bccb00010bbd20d39c9e1793ece72785e4fb39c80f092eccb6000287809c80f092e0012785e4f80560007817
noncomputable def c2543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090190) c2543tl c2543tr
noncomputable def c2543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3c2e03c00038000), (unpackWindows 11 3 5 0x1996f39ca73902732dd33992732015800240028000), c2543t⟩
theorem c2543tl_closed : every (GhostNGram.checkLocal c2543M c2543S 2) c2543tl.values = true := by
  decide +kernel
theorem c2543tr_closed : every (GhostNGram.checkLocal c2543M c2543S 2) c2543tr.values = true := by
  decide +kernel
theorem c2543t_closed : every (GhostNGram.checkLocal c2543M c2543S 2) c2543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090190) c2543tl c2543tr (by decide +kernel) c2543tl_closed c2543tr_closed
noncomputable def c2543 : VerifiedNonhalting4 := ⟨c2543M,
  GhostNGram.check_neverHalts c2543M c2543S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2543t_closed)⟩
noncomputable def c2544M : Machine 4 := unpackMachine4 8777597217
noncomputable def c2544tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff40cfd333f4c3fd003c40ff1000c03330300c4c0fd
noncomputable def c2544tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cf0cfcc0ff30ffcc3fcecc0c8300e0cf3803f3
noncomputable def c2544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2544tl c2544tr
noncomputable def c2544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2544t⟩
theorem c2544tl_closed : every (GhostNGram.checkLocal c2544M c2544S 2) c2544tl.values = true := by
  decide +kernel
theorem c2544tr_closed : every (GhostNGram.checkLocal c2544M c2544S 2) c2544tr.values = true := by
  decide +kernel
theorem c2544t_closed : every (GhostNGram.checkLocal c2544M c2544S 2) c2544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2544tl c2544tr (by decide +kernel) c2544tl_closed c2544tr_closed
noncomputable def c2544 : VerifiedNonhalting4 := ⟨c2544M,
  GhostNGram.check_neverHalts c2544M c2544S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2544t_closed)⟩
noncomputable def c2545M : Machine 4 := unpackMachine4 8841597217
noncomputable def c2545t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff33033c0ff20c03803f3003c40cfd000c03330300c73032
noncomputable def c2545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2545t⟩
theorem c2545t_closed : every (GhostNGram.checkLocal c2545M c2545S 2) c2545t.values = true := by
  decide +kernel
noncomputable def c2545 : VerifiedNonhalting4 := ⟨c2545M,
  GhostNGram.check_neverHalts c2545M c2545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2545t_closed)⟩
noncomputable def c2546M : Machine 4 := unpackMachine4 8905597217
noncomputable def c2546t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033c300e00fcc0ff3003c40cfd000c03330300c73032
noncomputable def c2546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2546t⟩
theorem c2546t_closed : every (GhostNGram.checkLocal c2546M c2546S 2) c2546t.values = true := by
  decide +kernel
noncomputable def c2546 : VerifiedNonhalting4 := ⟨c2546M,
  GhostNGram.check_neverHalts c2546M c2546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2546t_closed)⟩
noncomputable def c2547M : Machine 4 := unpackMachine4 9353469217
noncomputable def c2547tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3747f7b0ba0dd15dec2e80007f7b0ba0951fdec2e8000577b0ba00000000060000077b0180000bdec2e8254577b0ba0
noncomputable def c2547tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x292a000091d0001d80ca040001fac5150001d85d4551ba0000281dd2403c2f400540000281a4a80000a040000003281
noncomputable def c2547tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2562217413584) c2547tllll c2547tlllr
noncomputable def c2547tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa41fbddc146e9d85d4f68f40007dc101507ef7704000761753d0001d85dea692a76177a946e9d85dea692a761753d
noncomputable def c2547tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11ba1fac7c903d1def77068f477bddc1a4a87eb1f240a477bddc103d07ef77068f41fbddc10151def77068a477bddc1
noncomputable def c2547tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2792835767745) c2547tllrl c2547tllrr
noncomputable def c2547tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672058529) c2547tlll c2547tllr
noncomputable def c2547tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x254977accd12a3603b334548d80eccd17a3603b334654900eccd146e9deb1f2692a1e177c946e8785df2774900eccd1
noncomputable def c2547tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5477ac56da2907eb15b40f41fac56da3d07eb15b40541fac56d2a37deb334548df7accd17a37deb33440a41fac56d
noncomputable def c2547tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3799292497105) c2547tlrll c2547tlrlr
noncomputable def c2547tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11ba1fbd975a4a803f65d51ba00fd975a4a87ef65d692a0007975a291deb15b40f477ac56da3d1deb15b51ba0007975
noncomputable def c2547tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x37490000a1e000a0001038002f7b040e9524000287b742800038246e9def65d4a828000382950a0000e0a5490000382
noncomputable def c2547tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2828898392437) c2547tlrrl c2547tlrrr
noncomputable def c2547tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44148901229) c2547tlrl c2547tlrr
noncomputable def c2547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2828898322377) c2547tll c2547tlr
noncomputable def c2547trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x374780fdeb2521403f7ac9e8500fdeb2951e03f7ac800500fdeb20172001faca92c8007eb246f2001fac8a8500fdeb2
noncomputable def c2547trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1e8577bdeb246f27ef7ac8a8577bdeb25215def7acb7479fbdeb252147ef7ac9e851fbdeb2951e7ef7aca92c9fbdeb2
noncomputable def c2547trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722929966770) c2547trlll c2547trllr
noncomputable def c2547trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7f7b045e0015dec117a54577b045edd15dec117a54780f045edd1fdef7aca92cf7bdeb246f3def7acb74780f045e
noncomputable def c2547trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x25491fbda762a3603f69d948d80fda767a3603f69da54900fda76dd1fdec117a5490007a76dd24001e9db74900fda76
noncomputable def c2547trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2561939276894) c2547trlrl c2547trlrr
noncomputable def c2547trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2561939332786) c2547trll c2547trlr
noncomputable def c2547trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5400076172a37def69d948df7bda767a37def69da54977bda762a367ef69d948d9fbda767a367ef69db74977bda76
noncomputable def c2547trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa477bd82b03d07ef60ae8f41fbd82b0151def60ac0a41fbd82b46e8001d85c0001fbd82b01507ef60ae8a41fbd82b
noncomputable def c2547trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2828772865559) c2547trrll c2547trrlr
noncomputable def c2547trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x254900fd66746e9def58fe92a000784b000a03f599d1ba1fbd63f03d1def60ae8f477bd82ba4a87ef58fe92a77bd63f
noncomputable def c2547trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7a37def599ca8df7bd6675237def599e54977bd6672a3603f599d48d80fd6677a3603f599f74977bd667
noncomputable def c2547trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3799168046695) c2547trrrl c2547trrrr
noncomputable def c2547trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2792928041003) c2547trrl c2547trrr
noncomputable def c2547tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3799200291446) c2547trl c2547trr
noncomputable def c2547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2099567921694) c2547tl c2547tr
noncomputable def c2547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1def4fde80fdef6003c00038000), (unpackWindows 20 3 5 0x7a36a46ca8da374a4a9ba4a5496e8f951e003f7454a8a001547a00f45148029002a00028000), c2547t⟩
theorem c2547tllll_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tllll.values = true := by
  decide +kernel
theorem c2547tlllr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tlllr.values = true := by
  decide +kernel
theorem c2547tlll_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2562217413584) c2547tllll c2547tlllr (by decide +kernel) c2547tllll_closed c2547tlllr_closed
theorem c2547tllrl_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tllrl.values = true := by
  decide +kernel
theorem c2547tllrr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tllrr.values = true := by
  decide +kernel
theorem c2547tllr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2792835767745) c2547tllrl c2547tllrr (by decide +kernel) c2547tllrl_closed c2547tllrr_closed
theorem c2547tll_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672058529) c2547tlll c2547tllr (by decide +kernel) c2547tlll_closed c2547tllr_closed
theorem c2547tlrll_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tlrll.values = true := by
  decide +kernel
theorem c2547tlrlr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tlrlr.values = true := by
  decide +kernel
theorem c2547tlrl_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3799292497105) c2547tlrll c2547tlrlr (by decide +kernel) c2547tlrll_closed c2547tlrlr_closed
theorem c2547tlrrl_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tlrrl.values = true := by
  decide +kernel
theorem c2547tlrrr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tlrrr.values = true := by
  decide +kernel
theorem c2547tlrr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2828898392437) c2547tlrrl c2547tlrrr (by decide +kernel) c2547tlrrl_closed c2547tlrrr_closed
theorem c2547tlr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44148901229) c2547tlrl c2547tlrr (by decide +kernel) c2547tlrl_closed c2547tlrr_closed
theorem c2547tl_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2828898322377) c2547tll c2547tlr (by decide +kernel) c2547tll_closed c2547tlr_closed
theorem c2547trlll_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trlll.values = true := by
  decide +kernel
theorem c2547trllr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trllr.values = true := by
  decide +kernel
theorem c2547trll_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722929966770) c2547trlll c2547trllr (by decide +kernel) c2547trlll_closed c2547trllr_closed
theorem c2547trlrl_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trlrl.values = true := by
  decide +kernel
theorem c2547trlrr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trlrr.values = true := by
  decide +kernel
theorem c2547trlr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2561939276894) c2547trlrl c2547trlrr (by decide +kernel) c2547trlrl_closed c2547trlrr_closed
theorem c2547trl_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2561939332786) c2547trll c2547trlr (by decide +kernel) c2547trll_closed c2547trlr_closed
theorem c2547trrll_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trrll.values = true := by
  decide +kernel
theorem c2547trrlr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trrlr.values = true := by
  decide +kernel
theorem c2547trrl_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2828772865559) c2547trrll c2547trrlr (by decide +kernel) c2547trrll_closed c2547trrlr_closed
theorem c2547trrrl_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trrrl.values = true := by
  decide +kernel
theorem c2547trrrr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trrrr.values = true := by
  decide +kernel
theorem c2547trrr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3799168046695) c2547trrrl c2547trrrr (by decide +kernel) c2547trrrl_closed c2547trrrr_closed
theorem c2547trr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2792928041003) c2547trrl c2547trrr (by decide +kernel) c2547trrl_closed c2547trrr_closed
theorem c2547tr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3799200291446) c2547trl c2547trr (by decide +kernel) c2547trl_closed c2547trr_closed
theorem c2547t_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2099567921694) c2547tl c2547tr (by decide +kernel) c2547tl_closed c2547tr_closed
noncomputable def c2547 : VerifiedNonhalting4 := ⟨c2547M,
  GhostNGram.check_neverHalts c2547M c2547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2547t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c2549M : Machine 4 := unpackMachine4 8969493217
noncomputable def c2549tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0cb3f32003c40f0dcc0c8333133cc4c031000c00c30330c43f31
noncomputable def c2549tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f3c3fcf3033ccccf0cf3cfff20c038f3f23f3cb33f2cffc83c0e
noncomputable def c2549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2549tl c2549tr
noncomputable def c2549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2549t⟩
theorem c2549tl_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549tl.values = true := by
  decide +kernel
theorem c2549tr_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549tr.values = true := by
  decide +kernel
theorem c2549t_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2549tl c2549tr (by decide +kernel) c2549tl_closed c2549tr_closed
noncomputable def c2549 : VerifiedNonhalting4 := ⟨c2549M,
  GhostNGram.check_neverHalts c2549M c2549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2549t_closed)⟩
noncomputable def c2550M : Machine 4 := unpackMachine4 9353509217
noncomputable def c2550tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3130cc43331cccc4cc31000c00330300c40331
noncomputable def c2550tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc4ccf130fc4c0f10fcc73f31003c40cf1
noncomputable def c2550tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c2550tlll c2550tllr
noncomputable def c2550tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f34cccd30f34cf0d33034c30d03c34c0cd
noncomputable def c2550tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccb33320fccb3c32cc0c80c320f0c83332
noncomputable def c2550tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2550tlrl c2550tlrr
noncomputable def c2550tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c2550tll c2550tlr
noncomputable def c2550trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff20cfcb33f23cfcb3cf2cc3c8f0f20f3c8fcf2
noncomputable def c2550trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc38330eccc383c0e3ffc8300ecc03b3c0e
noncomputable def c2550trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c2550trll c2550trlr
noncomputable def c2550trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c00cf3033f3fcecc33b3cceccf3800c3
noncomputable def c2550trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3ccfcf0ff3f33cf00f3cc3cf0cf3c0fcf
noncomputable def c2550trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52431) c2550trrl c2550trrr
noncomputable def c2550tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c2550trl c2550trr
noncomputable def c2550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2550tl c2550tr
noncomputable def c2550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2550t⟩
theorem c2550tlll_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550tlll.values = true := by
  decide +kernel
theorem c2550tllr_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550tllr.values = true := by
  decide +kernel
theorem c2550tll_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c2550tlll c2550tllr (by decide +kernel) c2550tlll_closed c2550tllr_closed
theorem c2550tlrl_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550tlrl.values = true := by
  decide +kernel
theorem c2550tlrr_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550tlrr.values = true := by
  decide +kernel
theorem c2550tlr_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2550tlrl c2550tlrr (by decide +kernel) c2550tlrl_closed c2550tlrr_closed
theorem c2550tl_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c2550tll c2550tlr (by decide +kernel) c2550tll_closed c2550tlr_closed
theorem c2550trll_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550trll.values = true := by
  decide +kernel
theorem c2550trlr_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550trlr.values = true := by
  decide +kernel
theorem c2550trl_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c2550trll c2550trlr (by decide +kernel) c2550trll_closed c2550trlr_closed
theorem c2550trrl_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550trrl.values = true := by
  decide +kernel
theorem c2550trrr_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550trrr.values = true := by
  decide +kernel
theorem c2550trr_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52431) c2550trrl c2550trrr (by decide +kernel) c2550trrl_closed c2550trrr_closed
theorem c2550tr_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c2550trl c2550trr (by decide +kernel) c2550trl_closed c2550trr_closed
theorem c2550t_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2550tl c2550tr (by decide +kernel) c2550tl_closed c2550tr_closed
noncomputable def c2550 : VerifiedNonhalting4 := ⟨c2550M,
  GhostNGram.check_neverHalts c2550M c2550S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2550t_closed)⟩
noncomputable def c2551M : Machine 4 := unpackMachine4 9993509217
noncomputable def c2551tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c40ff103cc4cf310fcc4033130cc4c031000c003f0330c43331
noncomputable def c2551tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc830f20cccb33320fccb3032030c8c3cd30334cccd33f373c32
noncomputable def c2551tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c2551tll c2551tlr
noncomputable def c2551trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0383c0e0ffcb3ff23ffc833f2ccfcb3cf23c3c83cf23f3c8f3f2
noncomputable def c2551trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfcf0ff3cc3cf0cf3c0fcf0333ccccf0ff3800f33033c03cf
noncomputable def c2551tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c2551trl c2551trr
noncomputable def c2551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2551tl c2551tr
noncomputable def c2551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2551t⟩
theorem c2551tll_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551tll.values = true := by
  decide +kernel
theorem c2551tlr_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551tlr.values = true := by
  decide +kernel
theorem c2551tl_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c2551tll c2551tlr (by decide +kernel) c2551tll_closed c2551tlr_closed
theorem c2551trl_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551trl.values = true := by
  decide +kernel
theorem c2551trr_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551trr.values = true := by
  decide +kernel
theorem c2551tr_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c2551trl c2551trr (by decide +kernel) c2551trl_closed c2551trr_closed
theorem c2551t_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2551tl c2551tr (by decide +kernel) c2551tl_closed c2551tr_closed
noncomputable def c2551 : VerifiedNonhalting4 := ⟨c2551M,
  GhostNGram.check_neverHalts c2551M c2551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2551t_closed)⟩
noncomputable def c2552M : Machine 4 := unpackMachine4 9353517217
noncomputable def c2552tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc8f0f203c373032cf0c8cf310fcc4cc31000c0c0310ccc400f1
noncomputable def c2552tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f3c3fcf3033ccccf0cf3c300e0f03b3ff2ccfc8f3f23ffc80c03
noncomputable def c2552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c2552tl c2552tr
noncomputable def c2552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2552t⟩
theorem c2552tl_closed : every (GhostNGram.checkLocal c2552M c2552S 2) c2552tl.values = true := by
  decide +kernel
theorem c2552tr_closed : every (GhostNGram.checkLocal c2552M c2552S 2) c2552tr.values = true := by
  decide +kernel
theorem c2552t_closed : every (GhostNGram.checkLocal c2552M c2552S 2) c2552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c2552tl c2552tr (by decide +kernel) c2552tl_closed c2552tr_closed
noncomputable def c2552 : VerifiedNonhalting4 := ⟨c2552M,
  GhostNGram.check_neverHalts c2552M c2552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2552t_closed)⟩
noncomputable def c2553M : Machine 4 := unpackMachine4 8969533297
noncomputable def c2553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd0cf733d03c73313cc70f130c4fccc0c4ff000c0cf03330331
noncomputable def c2553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cf3038ff2ffc8cf230cbc32f3cb00f
noncomputable def c2553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2553tl c2553tr
noncomputable def c2553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2553t⟩
theorem c2553tl_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553tl.values = true := by
  decide +kernel
theorem c2553tr_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553tr.values = true := by
  decide +kernel
theorem c2553t_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2553tl c2553tr (by decide +kernel) c2553tl_closed c2553tr_closed
noncomputable def c2553 : VerifiedNonhalting4 := ⟨c2553M,
  GhostNGram.check_neverHalts c2553M c2553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2553t_closed)⟩
noncomputable def c2554M : Machine 4 := unpackMachine4 8969573217
noncomputable def c2554tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf3d300f40f3d00fc43331003c40ff10ffc033f003fc00cf0000c030f00f3c0c031
noncomputable def c2554tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cf0ff38c0cf0f338300e0c33833ce3c3c8cffdcc0c8c3fd333f403fd03ff4fcf2
noncomputable def c2554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2554tl c2554tr
noncomputable def c2554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2554t⟩
theorem c2554tl_closed : every (GhostNGram.checkLocal c2554M c2554S 2) c2554tl.values = true := by
  decide +kernel
theorem c2554tr_closed : every (GhostNGram.checkLocal c2554M c2554S 2) c2554tr.values = true := by
  decide +kernel
theorem c2554t_closed : every (GhostNGram.checkLocal c2554M c2554S 2) c2554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2554tl c2554tr (by decide +kernel) c2554tl_closed c2554tr_closed
noncomputable def c2554 : VerifiedNonhalting4 := ⟨c2554M,
  GhostNGram.check_neverHalts c2554M c2554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2554t_closed)⟩
noncomputable def c2555M : Machine 4 := unpackMachine4 9353589217
noncomputable def c2555tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fc4cff1cfcc400f1033c7333103cc4c031000c00f300ccc43f31
noncomputable def c2555tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f2033cb30320c3cb30f2333f4c3fd03cf4cf3d303f4cffd
noncomputable def c2555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c2555tll c2555tlr
noncomputable def c2555trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc33b3cce3ffc8300e0fc38f3f20ffc833f2cf3c8fcf2ccfcb3ff2
noncomputable def c2555trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcfcff3f33cf03f3ccfcf00f3cc3cfcff3803c33033c33cf
noncomputable def c2555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c2555trl c2555trr
noncomputable def c2555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c2555tl c2555tr
noncomputable def c2555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c2555t⟩
theorem c2555tll_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555tll.values = true := by
  decide +kernel
theorem c2555tlr_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555tlr.values = true := by
  decide +kernel
theorem c2555tl_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c2555tll c2555tlr (by decide +kernel) c2555tll_closed c2555tlr_closed
theorem c2555trl_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555trl.values = true := by
  decide +kernel
theorem c2555trr_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555trr.values = true := by
  decide +kernel
theorem c2555tr_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c2555trl c2555trr (by decide +kernel) c2555trl_closed c2555trr_closed
theorem c2555t_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c2555tl c2555tr (by decide +kernel) c2555tl_closed c2555tr_closed
noncomputable def c2555 : VerifiedNonhalting4 := ⟨c2555M,
  GhostNGram.check_neverHalts c2555M c2555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2555t_closed)⟩
noncomputable def c2556M : Machine 4 := unpackMachine4 9993589217
noncomputable def c2556tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff4cffd03cf4c0fd333f40f31003c4c031000c00ff00ccc40ff1
noncomputable def c2556tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c0fcf0ff3803f33033c3ff20c038fcf23c3c80cf20cfc833ce
noncomputable def c2556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2556tl c2556tr
noncomputable def c2556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2556t⟩
theorem c2556tl_closed : every (GhostNGram.checkLocal c2556M c2556S 2) c2556tl.values = true := by
  decide +kernel
theorem c2556tr_closed : every (GhostNGram.checkLocal c2556M c2556S 2) c2556tr.values = true := by
  decide +kernel
theorem c2556t_closed : every (GhostNGram.checkLocal c2556M c2556S 2) c2556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2556tl c2556tr (by decide +kernel) c2556tl_closed c2556tr_closed
noncomputable def c2556 : VerifiedNonhalting4 := ⟨c2556M,
  GhostNGram.check_neverHalts c2556M c2556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2556t_closed)⟩
noncomputable def c2557M : Machine 4 := unpackMachine4 10313445257
noncomputable def c2557tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x332033c4ccf1cc0c800f1000c0030c300c4c0f1
noncomputable def c2557tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf0330cc0cf0333c330ecccc8300ecc03b330e
noncomputable def c2557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c2557tl c2557tr
noncomputable def c2557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2557t⟩
theorem c2557tl_closed : every (GhostNGram.checkLocal c2557M c2557S 2) c2557tl.values = true := by
  decide +kernel
theorem c2557tr_closed : every (GhostNGram.checkLocal c2557M c2557S 2) c2557tr.values = true := by
  decide +kernel
theorem c2557t_closed : every (GhostNGram.checkLocal c2557M c2557S 2) c2557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c2557tl c2557tr (by decide +kernel) c2557tl_closed c2557tr_closed
noncomputable def c2557 : VerifiedNonhalting4 := ⟨c2557M,
  GhostNGram.check_neverHalts c2557M c2557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2557t_closed)⟩
noncomputable def c2558M : Machine 4 := unpackMachine4 10313445277
noncomputable def c2558tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc833320c0c80cf1333c73032003c40031300c400cc000c0030c03330c0f1
noncomputable def c2558tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333ccccf0033c0cc300f0cc0cf0cc3b300e00c38000e003c80cf20c03b330e
noncomputable def c2558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c2558tl c2558tr
noncomputable def c2558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2558t⟩
theorem c2558tl_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tl.values = true := by
  decide +kernel
theorem c2558tr_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tr.values = true := by
  decide +kernel
theorem c2558t_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c2558tl c2558tr (by decide +kernel) c2558tl_closed c2558tr_closed
noncomputable def c2558 : VerifiedNonhalting4 := ⟨c2558M,
  GhostNGram.check_neverHalts c2558M c2558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2558t_closed)⟩
noncomputable def c2559M : Machine 4 := unpackMachine4 10313445297
noncomputable def c2559t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033c0ccf0030c300e0000c0cc300cc800f1cc0c8030c000c0000c300c43332
noncomputable def c2559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2559t⟩
theorem c2559t_closed : every (GhostNGram.checkLocal c2559M c2559S 2) c2559t.values = true := by
  decide +kernel
noncomputable def c2559 : VerifiedNonhalting4 := ⟨c2559M,
  GhostNGram.check_neverHalts c2559M c2559S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2559t_closed)⟩
noncomputable def c2560M : Machine 4 := unpackMachine4 10313445337
noncomputable def c2560tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccb3332cf0c800f1cc0c8033230cc4c031330c4030c000c00c3003c30cf31
noncomputable def c2560tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3c0ccf0330cc0cf3333f3ff20c03b3cf2cfccb30f2ccfc83c0e
noncomputable def c2560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c2560tl c2560tr
noncomputable def c2560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2560t⟩
theorem c2560tl_closed : every (GhostNGram.checkLocal c2560M c2560S 2) c2560tl.values = true := by
  decide +kernel
theorem c2560tr_closed : every (GhostNGram.checkLocal c2560M c2560S 2) c2560tr.values = true := by
  decide +kernel
theorem c2560t_closed : every (GhostNGram.checkLocal c2560M c2560S 2) c2560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c2560tl c2560tr (by decide +kernel) c2560tl_closed c2560tr_closed
noncomputable def c2560 : VerifiedNonhalting4 := ⟨c2560M,
  GhostNGram.check_neverHalts c2560M c2560S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2560t_closed)⟩
noncomputable def c2561M : Machine 4 := unpackMachine4 10313445357
noncomputable def c2561t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033c0ccf0ccc8300e0330c00f1cc0c8c031000c0030c030c40332
noncomputable def c2561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2561t⟩
theorem c2561t_closed : every (GhostNGram.checkLocal c2561M c2561S 2) c2561t.values = true := by
  decide +kernel
noncomputable def c2561 : VerifiedNonhalting4 := ⟨c2561M,
  GhostNGram.check_neverHalts c2561M c2561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2561t_closed)⟩
noncomputable def c2562M : Machine 4 := unpackMachine4 10313445377
noncomputable def c2562tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcccb3c3200ccb3032003c40032030c8c331300c4cc3100c300030000300c0c03c30cf31
noncomputable def c2562tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf3333cc3cf3033c00c30330c0ccf0c03b33f2cffcb30f20fccb3f32cf3c83c0e
noncomputable def c2562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c2562tl c2562tr
noncomputable def c2562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2562t⟩
theorem c2562tl_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562tl.values = true := by
  decide +kernel
theorem c2562tr_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562tr.values = true := by
  decide +kernel
theorem c2562t_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c2562tl c2562tr (by decide +kernel) c2562tl_closed c2562tr_closed
noncomputable def c2562 : VerifiedNonhalting4 := ⟨c2562M,
  GhostNGram.check_neverHalts c2562M c2562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2562t_closed)⟩
noncomputable def c2563M : Machine 4 := unpackMachine4 10313445397
noncomputable def c2563tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc80cf1333c73032300c400f1000c0033000c30c0f1
noncomputable def c2563tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333c0cc33033c0ccf0cc3b330ecccc8300ecc0380c03
noncomputable def c2563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c2563tl c2563tr
noncomputable def c2563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2563t⟩
theorem c2563tl_closed : every (GhostNGram.checkLocal c2563M c2563S 2) c2563tl.values = true := by
  decide +kernel
theorem c2563tr_closed : every (GhostNGram.checkLocal c2563M c2563S 2) c2563tr.values = true := by
  decide +kernel
theorem c2563t_closed : every (GhostNGram.checkLocal c2563M c2563S 2) c2563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c2563tl c2563tr (by decide +kernel) c2563tl_closed c2563tr_closed
noncomputable def c2563 : VerifiedNonhalting4 := ⟨c2563M,
  GhostNGram.check_neverHalts c2563M c2563S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2563t_closed)⟩
noncomputable def c2564M : Machine 4 := unpackMachine4 10313445457
noncomputable def c2564tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f1cc3c4c0f1003c700f1f03c7c33c300c7033c000c0033c30cf3c031
noncomputable def c2564tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccb3332c0cc8c332f0ccb3cf1cc0cbccf1c33c4ccf10f3c40332
noncomputable def c2564tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2564tll c2564tlr
noncomputable def c2564trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330f0cc30cc3b330e3cc3b030e30c38f00e0c03b300e00c3bc30e
noncomputable def c2564trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33f3ccfc333ccccff333cc0cff033f3cc3f330c3cc33f30c0ccf
noncomputable def c2564tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52419) c2564trl c2564trr
noncomputable def c2564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c2564tl c2564tr
noncomputable def c2564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c2564t⟩
theorem c2564tll_closed : every (GhostNGram.checkLocal c2564M c2564S 2) c2564tll.values = true := by
  decide +kernel
theorem c2564tlr_closed : every (GhostNGram.checkLocal c2564M c2564S 2) c2564tlr.values = true := by
  decide +kernel
theorem c2564tl_closed : every (GhostNGram.checkLocal c2564M c2564S 2) c2564tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2564tll c2564tlr (by decide +kernel) c2564tll_closed c2564tlr_closed
theorem c2564trl_closed : every (GhostNGram.checkLocal c2564M c2564S 2) c2564trl.values = true := by
  decide +kernel
theorem c2564trr_closed : every (GhostNGram.checkLocal c2564M c2564S 2) c2564trr.values = true := by
  decide +kernel
theorem c2564tr_closed : every (GhostNGram.checkLocal c2564M c2564S 2) c2564tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52419) c2564trl c2564trr (by decide +kernel) c2564trl_closed c2564trr_closed
theorem c2564t_closed : every (GhostNGram.checkLocal c2564M c2564S 2) c2564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c2564tl c2564tr (by decide +kernel) c2564tl_closed c2564tr_closed
noncomputable def c2564 : VerifiedNonhalting4 := ⟨c2564M,
  GhostNGram.check_neverHalts c2564M c2564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2564t_closed)⟩
noncomputable def c2565M : Machine 4 := unpackMachine4 10313445477
noncomputable def c2565tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf32cc0c803320ccc8c031000c0033c03cf000f1
noncomputable def c2565tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf3033c0ccf00f3c300e0f3c833f20ffc80cc3
noncomputable def c2565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2565tl c2565tr
noncomputable def c2565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2565t⟩
theorem c2565tl_closed : every (GhostNGram.checkLocal c2565M c2565S 2) c2565tl.values = true := by
  decide +kernel
theorem c2565tr_closed : every (GhostNGram.checkLocal c2565M c2565S 2) c2565tr.values = true := by
  decide +kernel
theorem c2565t_closed : every (GhostNGram.checkLocal c2565M c2565S 2) c2565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2565tl c2565tr (by decide +kernel) c2565tl_closed c2565tr_closed
noncomputable def c2565 : VerifiedNonhalting4 := ⟨c2565M,
  GhostNGram.check_neverHalts c2565M c2565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2565t_closed)⟩
noncomputable def c2566M : Machine 4 := unpackMachine4 10313445497
noncomputable def c2566tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f10c3c400f1300c7c031c03c7033c30cf0c03c000c0c03000cf3c33c
noncomputable def c2566tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc8300ef0cc83332cccc80332c0cc8ccf1033c70cf1cc0c8c332
noncomputable def c2566tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c2566tll c2566tlr
noncomputable def c2566trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330f0cc3cc00c30c3cc30fc30e0cc3b030e3c038030e30c3b330e
noncomputable def c2566trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33f3ccfc333ccccff333cc0cff033f3cc3f330c3cc33f30c0ccf
noncomputable def c2566tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52419) c2566trl c2566trr
noncomputable def c2566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c2566tl c2566tr
noncomputable def c2566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c2566t⟩
theorem c2566tll_closed : every (GhostNGram.checkLocal c2566M c2566S 2) c2566tll.values = true := by
  decide +kernel
theorem c2566tlr_closed : every (GhostNGram.checkLocal c2566M c2566S 2) c2566tlr.values = true := by
  decide +kernel
theorem c2566tl_closed : every (GhostNGram.checkLocal c2566M c2566S 2) c2566tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c2566tll c2566tlr (by decide +kernel) c2566tll_closed c2566tlr_closed
theorem c2566trl_closed : every (GhostNGram.checkLocal c2566M c2566S 2) c2566trl.values = true := by
  decide +kernel
theorem c2566trr_closed : every (GhostNGram.checkLocal c2566M c2566S 2) c2566trr.values = true := by
  decide +kernel
theorem c2566tr_closed : every (GhostNGram.checkLocal c2566M c2566S 2) c2566tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52419) c2566trl c2566trr (by decide +kernel) c2566trl_closed c2566trr_closed
theorem c2566t_closed : every (GhostNGram.checkLocal c2566M c2566S 2) c2566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c2566tl c2566tr (by decide +kernel) c2566tl_closed c2566tr_closed
noncomputable def c2566 : VerifiedNonhalting4 := ⟨c2566M,
  GhostNGram.check_neverHalts c2566M c2566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2566t_closed)⟩
noncomputable def c2567M : Machine 4 := unpackMachine4 10313445557
noncomputable def c2567tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x332033c4ccf1cc0c800f1000c0033c300c4c0f1
noncomputable def c2567tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf0330cc0cf0333c330ecccc8300ecc03b330e
noncomputable def c2567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c2567tl c2567tr
noncomputable def c2567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2567t⟩
theorem c2567tl_closed : every (GhostNGram.checkLocal c2567M c2567S 2) c2567tl.values = true := by
  decide +kernel
theorem c2567tr_closed : every (GhostNGram.checkLocal c2567M c2567S 2) c2567tr.values = true := by
  decide +kernel
theorem c2567t_closed : every (GhostNGram.checkLocal c2567M c2567S 2) c2567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c2567tl c2567tr (by decide +kernel) c2567tl_closed c2567tr_closed
noncomputable def c2567 : VerifiedNonhalting4 := ⟨c2567M,
  GhostNGram.check_neverHalts c2567M c2567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2567t_closed)⟩
noncomputable def c2568M : Machine 4 := unpackMachine4 10313445577
noncomputable def c2568tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc8c031003c73032033f003fc000c0033c003f00ffc
noncomputable def c2568tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf00f0c0fc33033c300e033c803f203fc80cc3
noncomputable def c2568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c2568tl c2568tr
noncomputable def c2568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2568t⟩
theorem c2568tl_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568tl.values = true := by
  decide +kernel
theorem c2568tr_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568tr.values = true := by
  decide +kernel
theorem c2568t_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c2568tl c2568tr (by decide +kernel) c2568tl_closed c2568tr_closed
noncomputable def c2568 : VerifiedNonhalting4 := ⟨c2568M,
  GhostNGram.check_neverHalts c2568M c2568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2568t_closed)⟩
noncomputable def c2569M : Machine 4 := unpackMachine4 10313445597
noncomputable def c2569t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cf0333c33320c0380cc3003c73032000c0033c300c40332
noncomputable def c2569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2569t⟩
theorem c2569t_closed : every (GhostNGram.checkLocal c2569M c2569S 2) c2569t.values = true := by
  decide +kernel
noncomputable def c2569 : VerifiedNonhalting4 := ⟨c2569M,
  GhostNGram.check_neverHalts c2569M c2569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2569t_closed)⟩
noncomputable def c2570M : Machine 4 := unpackMachine4 10377453217
noncomputable def c2570tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc34c30d30fc4c0f100fc4c00d300c40cf0c33c000f0000c30030c03c000f1
noncomputable def c2570tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf3333c0cc30f33b3cce3033f300e0c33b333200cc833320c03b30ce
noncomputable def c2570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2570tl c2570tr
noncomputable def c2570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2570t⟩
theorem c2570tl_closed : every (GhostNGram.checkLocal c2570M c2570S 2) c2570tl.values = true := by
  decide +kernel
theorem c2570tr_closed : every (GhostNGram.checkLocal c2570M c2570S 2) c2570tr.values = true := by
  decide +kernel
theorem c2570t_closed : every (GhostNGram.checkLocal c2570M c2570S 2) c2570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2570tl c2570tr (by decide +kernel) c2570tl_closed c2570tr_closed
noncomputable def c2570 : VerifiedNonhalting4 := ⟨c2570M,
  GhostNGram.check_neverHalts c2570M c2570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2570t_closed)⟩
noncomputable def c2571M : Machine 4 := unpackMachine4 10377493217
noncomputable def c2571tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccb3332cf0c80f0dcc0c80332003c4c33133cc4c031000c00c30330c4030d
noncomputable def c2571tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3c0ccf0330cc0cf3333f3ff20c03b3cf2cfccb30f2ccfc83c0e
noncomputable def c2571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c2571tl c2571tr
noncomputable def c2571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2571t⟩
theorem c2571tl_closed : every (GhostNGram.checkLocal c2571M c2571S 2) c2571tl.values = true := by
  decide +kernel
theorem c2571tr_closed : every (GhostNGram.checkLocal c2571M c2571S 2) c2571tr.values = true := by
  decide +kernel
theorem c2571t_closed : every (GhostNGram.checkLocal c2571M c2571S 2) c2571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c2571tl c2571tr (by decide +kernel) c2571tl_closed c2571tr_closed
noncomputable def c2571 : VerifiedNonhalting4 := ⟨c2571M,
  GhostNGram.check_neverHalts c2571M c2571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2571t_closed)⟩
noncomputable def c2572M : Machine 4 := unpackMachine4 10377573217
noncomputable def c2572tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0fd00cf4c33d03fc400f100fc4c03d0ffc033f003fc00cf0000c030f00f3c0c031
noncomputable def c2572tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf0330cc0cf0cf3830ce0f3383fce0cccb303200cc80ffd00ff4c3fd33ff4300e
noncomputable def c2572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c2572tl c2572tr
noncomputable def c2572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2572t⟩
theorem c2572tl_closed : every (GhostNGram.checkLocal c2572M c2572S 2) c2572tl.values = true := by
  decide +kernel
theorem c2572tr_closed : every (GhostNGram.checkLocal c2572M c2572S 2) c2572tr.values = true := by
  decide +kernel
theorem c2572t_closed : every (GhostNGram.checkLocal c2572M c2572S 2) c2572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c2572tl c2572tr (by decide +kernel) c2572tl_closed c2572tr_closed
noncomputable def c2572 : VerifiedNonhalting4 := ⟨c2572M,
  GhostNGram.check_neverHalts c2572M c2572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2572t_closed)⟩
noncomputable def c2573M : Machine 4 := unpackMachine4 10441445217
noncomputable def c2573tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3332333c7303200cc8c0f1000c0c031003c40cf1
noncomputable def c2573tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf0330cc0cf0333c330e0c03b300e00c3b330e
noncomputable def c2573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c2573tl c2573tr
noncomputable def c2573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2573t⟩
theorem c2573tl_closed : every (GhostNGram.checkLocal c2573M c2573S 2) c2573tl.values = true := by
  decide +kernel
theorem c2573tr_closed : every (GhostNGram.checkLocal c2573M c2573S 2) c2573tr.values = true := by
  decide +kernel
theorem c2573t_closed : every (GhostNGram.checkLocal c2573M c2573S 2) c2573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c2573tl c2573tr (by decide +kernel) c2573tl_closed c2573tr_closed
noncomputable def c2573 : VerifiedNonhalting4 := ⟨c2573M,
  GhostNGram.check_neverHalts c2573M c2573S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2573t_closed)⟩
noncomputable def c2574M : Machine 4 := unpackMachine4 10505445217
noncomputable def c2574tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc3c83f32cfcc83332cf0c80332ccccb3032003c4003230cc40030300c4cc3133cc40c32
noncomputable def c2574tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf3333cc3cf3033c030f03c3c0ccf0003c00c30330c300eccfcb3ff20f0380c0f
noncomputable def c2574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c2574tl c2574tr
noncomputable def c2574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2574t⟩
theorem c2574tl_closed : every (GhostNGram.checkLocal c2574M c2574S 2) c2574tl.values = true := by
  decide +kernel
theorem c2574tr_closed : every (GhostNGram.checkLocal c2574M c2574S 2) c2574tr.values = true := by
  decide +kernel
theorem c2574t_closed : every (GhostNGram.checkLocal c2574M c2574S 2) c2574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c2574tl c2574tr (by decide +kernel) c2574tl_closed c2574tr_closed
noncomputable def c2574 : VerifiedNonhalting4 := ⟨c2574M,
  GhostNGram.check_neverHalts c2574M c2574S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2574t_closed)⟩
noncomputable def c2575M : Machine 4 := unpackMachine4 10633445217
noncomputable def c2575tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x332033c4ccf1cc0c800f1000c00330300c4c0f1
noncomputable def c2575tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf0330cc0cf0333c330ecccc8300ecc03b330e
noncomputable def c2575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c2575tl c2575tr
noncomputable def c2575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2575t⟩
theorem c2575tl_closed : every (GhostNGram.checkLocal c2575M c2575S 2) c2575tl.values = true := by
  decide +kernel
theorem c2575tr_closed : every (GhostNGram.checkLocal c2575M c2575S 2) c2575tr.values = true := by
  decide +kernel
theorem c2575t_closed : every (GhostNGram.checkLocal c2575M c2575S 2) c2575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c2575tl c2575tr (by decide +kernel) c2575tl_closed c2575tr_closed
noncomputable def c2575 : VerifiedNonhalting4 := ⟨c2575M,
  GhostNGram.check_neverHalts c2575M c2575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2575t_closed)⟩
noncomputable def c2576M : Machine 4 := unpackMachine4 10697445217
noncomputable def c2576t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf3033c0ccf0c03830f20f3c80cc30cccb303200cc80331000c0c031003c40f32
noncomputable def c2576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c2576t⟩
theorem c2576t_closed : every (GhostNGram.checkLocal c2576M c2576S 2) c2576t.values = true := by
  decide +kernel
noncomputable def c2576 : VerifiedNonhalting4 := ⟨c2576M,
  GhostNGram.check_neverHalts c2576M c2576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2576t_closed)⟩
noncomputable def c2577M : Machine 4 := unpackMachine4 10761445217
noncomputable def c2577t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c300e0330cc0cfcc0c80332000c0c031003c43332
noncomputable def c2577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2577t⟩
theorem c2577t_closed : every (GhostNGram.checkLocal c2577M c2577S 2) c2577t.values = true := by
  decide +kernel
noncomputable def c2577 : VerifiedNonhalting4 := ⟨c2577M,
  GhostNGram.check_neverHalts c2577M c2577S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2577t_closed)⟩
noncomputable def c2578M : Machine 4 := unpackMachine4 10825445217
noncomputable def c2578tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfccb30f2cccc803320ccc83f32cc0c8cf31003c4cc31000c0c03130cc73c32
noncomputable def c2578tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3c0ccf0330cc0cf3333c00030300c300eccfcb3ff20f0380303
noncomputable def c2578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c2578tl c2578tr
noncomputable def c2578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2578t⟩
theorem c2578tl_closed : every (GhostNGram.checkLocal c2578M c2578S 2) c2578tl.values = true := by
  decide +kernel
theorem c2578tr_closed : every (GhostNGram.checkLocal c2578M c2578S 2) c2578tr.values = true := by
  decide +kernel
theorem c2578t_closed : every (GhostNGram.checkLocal c2578M c2578S 2) c2578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c2578tl c2578tr (by decide +kernel) c2578tl_closed c2578tr_closed
noncomputable def c2578 : VerifiedNonhalting4 := ⟨c2578M,
  GhostNGram.check_neverHalts c2578M c2578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2578t_closed)⟩
noncomputable def c2579M : Machine 4 := unpackMachine4 10953445257
noncomputable def c2579tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc8ccf1cc0c800f1000c0330c300c4c0f1
noncomputable def c2579tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3333cc0cf0333f330ecccc8300ecc0380cf3
noncomputable def c2579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c2579tl c2579tr
noncomputable def c2579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2579t⟩
theorem c2579tl_closed : every (GhostNGram.checkLocal c2579M c2579S 2) c2579tl.values = true := by
  decide +kernel
theorem c2579tr_closed : every (GhostNGram.checkLocal c2579M c2579S 2) c2579tr.values = true := by
  decide +kernel
theorem c2579t_closed : every (GhostNGram.checkLocal c2579M c2579S 2) c2579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c2579tl c2579tr (by decide +kernel) c2579tl_closed c2579tr_closed
noncomputable def c2579 : VerifiedNonhalting4 := ⟨c2579M,
  GhostNGram.check_neverHalts c2579M c2579S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2579t_closed)⟩
noncomputable def c2580M : Machine 4 := unpackMachine4 10953445277
noncomputable def c2580tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f330f0ccfc330f30c000c0330cccc33f30c
noncomputable def c2580tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33c7c0f1033c700f1c00c4c031003c4c0f1
noncomputable def c2580tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261324) c2580tlll c2580tllr
noncomputable def c2580tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0038ccf2f33c8c0f23cccbf332f03c8333230ccbc33200ccbccf10c0cb3032c0ccb3332
noncomputable def c2580tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2580tll c2580tlr
noncomputable def c2580trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3cc3cf3cf3ccccf3033cf0cf3f33ccf30e0cc3b330e30c3b300e00c3b030ef0c3bf30e
noncomputable def c2580trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff33f3ccf3f33fcccfc333ccccf0f33fc0cfc033cc0cffcfcc33f3ccfccf3f30033c0ccf
noncomputable def c2580tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261363) c2580trl c2580trr
noncomputable def c2580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2580tl c2580tr
noncomputable def c2580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2580t⟩
theorem c2580tlll_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580tlll.values = true := by
  decide +kernel
theorem c2580tllr_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580tllr.values = true := by
  decide +kernel
theorem c2580tll_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261324) c2580tlll c2580tllr (by decide +kernel) c2580tlll_closed c2580tllr_closed
theorem c2580tlr_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580tlr.values = true := by
  decide +kernel
theorem c2580tl_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2580tll c2580tlr (by decide +kernel) c2580tll_closed c2580tlr_closed
theorem c2580trl_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580trl.values = true := by
  decide +kernel
theorem c2580trr_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580trr.values = true := by
  decide +kernel
theorem c2580tr_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261363) c2580trl c2580trr (by decide +kernel) c2580trl_closed c2580trr_closed
theorem c2580t_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2580tl c2580tr (by decide +kernel) c2580tl_closed c2580tr_closed
noncomputable def c2580 : VerifiedNonhalting4 := ⟨c2580M,
  GhostNGram.check_neverHalts c2580M c2580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2580t_closed)⟩
noncomputable def c2581M : Machine 4 := unpackMachine4 10953445337
noncomputable def c2581tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccb3332cf0c800f1cc0c8033230cc4c031330c4330c000c00c0c0fc30cf31
noncomputable def c2581tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3c0ccf033ccc0cf3333f3ff20c03b3cf2cfccb30f2ccfc83c0e
noncomputable def c2581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c2581tl c2581tr
noncomputable def c2581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2581t⟩
theorem c2581tl_closed : every (GhostNGram.checkLocal c2581M c2581S 2) c2581tl.values = true := by
  decide +kernel
theorem c2581tr_closed : every (GhostNGram.checkLocal c2581M c2581S 2) c2581tr.values = true := by
  decide +kernel
theorem c2581t_closed : every (GhostNGram.checkLocal c2581M c2581S 2) c2581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c2581tl c2581tr (by decide +kernel) c2581tl_closed c2581tr_closed
noncomputable def c2581 : VerifiedNonhalting4 := ⟨c2581M,
  GhostNGram.check_neverHalts c2581M c2581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2581t_closed)⟩
noncomputable def c2582M : Machine 4 := unpackMachine4 10953445377
noncomputable def c2582tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333203cc800f1cc0c80332300c40331000c0330c0fc300f31
noncomputable def c2582tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3cc0cf0333c03cf0c0380c0e0f3c833f20ffc80cf3
noncomputable def c2582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2582tl c2582tr
noncomputable def c2582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2582t⟩
theorem c2582tl_closed : every (GhostNGram.checkLocal c2582M c2582S 2) c2582tl.values = true := by
  decide +kernel
theorem c2582tr_closed : every (GhostNGram.checkLocal c2582M c2582S 2) c2582tr.values = true := by
  decide +kernel
theorem c2582t_closed : every (GhostNGram.checkLocal c2582M c2582S 2) c2582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2582tl c2582tr (by decide +kernel) c2582tl_closed c2582tr_closed
noncomputable def c2582 : VerifiedNonhalting4 := ⟨c2582M,
  GhostNGram.check_neverHalts c2582M c2582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2582t_closed)⟩
noncomputable def c2583M : Machine 4 := unpackMachine4 10953445397
noncomputable def c2583tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcccc803320cccb3032003c40032cf0c8c331300c4cc310cc3000300c0303c0c0fc30cf31
noncomputable def c2583tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f3ccccf30f3cc0cf0003c0c0f0333c00f30c0383c0eccfcb3f32cc3cb3cf2cffc80cf3
noncomputable def c2583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c2583tl c2583tr
noncomputable def c2583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2583t⟩
theorem c2583tl_closed : every (GhostNGram.checkLocal c2583M c2583S 2) c2583tl.values = true := by
  decide +kernel
theorem c2583tr_closed : every (GhostNGram.checkLocal c2583M c2583S 2) c2583tr.values = true := by
  decide +kernel
theorem c2583t_closed : every (GhostNGram.checkLocal c2583M c2583S 2) c2583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c2583tl c2583tr (by decide +kernel) c2583tl_closed c2583tr_closed
noncomputable def c2583 : VerifiedNonhalting4 := ⟨c2583M,
  GhostNGram.check_neverHalts c2583M c2583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2583t_closed)⟩
noncomputable def c2584M : Machine 4 := unpackMachine4 10953445457
noncomputable def c2584tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3c40cf1f03c700f1303c4f0f1f00c7f33c300c7333c000c0333c3ccf000f1
noncomputable def c2584tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf332fccc8333230ccbc332ccccb303200cc8fcf1333c7ccf1ff3c70332
noncomputable def c2584tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c2584tll c2584tlr
noncomputable def c2584trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333cfccf3033ccf30efcc3b0cf30cc38c30ef0c38030ecc03bf00ec0c3b330e
noncomputable def c2584trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfccfff33c3ccf3333fcccfcf33fc0cf0333ffcf3cf3ccfcf33033f0ccf
noncomputable def c2584tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c2584trl c2584trr
noncomputable def c2584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2584tl c2584tr
noncomputable def c2584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2584t⟩
theorem c2584tll_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584tll.values = true := by
  decide +kernel
theorem c2584tlr_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584tlr.values = true := by
  decide +kernel
theorem c2584tl_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c2584tll c2584tlr (by decide +kernel) c2584tll_closed c2584tlr_closed
theorem c2584trl_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584trl.values = true := by
  decide +kernel
theorem c2584trr_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584trr.values = true := by
  decide +kernel
theorem c2584tr_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c2584trl c2584trr (by decide +kernel) c2584trl_closed c2584trr_closed
theorem c2584t_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2584tl c2584tr (by decide +kernel) c2584tl_closed c2584tr_closed
noncomputable def c2584 : VerifiedNonhalting4 := ⟨c2584M,
  GhostNGram.check_neverHalts c2584M c2584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2584t_closed)⟩
noncomputable def c2585M : Machine 4 := unpackMachine4 10953445597
noncomputable def c2585t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cf0333c33320c0380cf3003c73032000c0333c300c40332
noncomputable def c2585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2585t⟩
theorem c2585t_closed : every (GhostNGram.checkLocal c2585M c2585S 2) c2585t.values = true := by
  decide +kernel
noncomputable def c2585 : VerifiedNonhalting4 := ⟨c2585M,
  GhostNGram.check_neverHalts c2585M c2585S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2585t_closed)⟩
noncomputable def c2586M : Machine 4 := unpackMachine4 11017453217
noncomputable def c2586tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc031c33c0ccf0f33c0c0f0000c30030c03c3c0f0
noncomputable def c2586tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc4ccf1f33c40cf1c03c4c0f1f03c70cf1
noncomputable def c2586tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2586tlll c2586tllr
noncomputable def c2586tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330df0034c30df0c37f3f10cfc733f13cfc4c00d
noncomputable def c2586tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc8c332f0cc803323cc37f30dcc0cb0332
noncomputable def c2586tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c2586tlrl c2586tlrr
noncomputable def c2586tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c2586tll c2586tlr
noncomputable def c2586trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ec0c38c30ef0c3b300e3cccbf3320c038030e
noncomputable def c2586trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff33b3cce3f338f0ce3cc3bf30ecc33bf0ce
noncomputable def c2586trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c2586trll c2586trlr
noncomputable def c2586trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033cfcf3ff3cc3cf3c33ccccf3f33cf3cf3
noncomputable def c2586trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff33f3ccf3f33fcccf0333f0ccf3333c3ccf
noncomputable def c2586trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245967) c2586trrl c2586trrr
noncomputable def c2586tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c2586trl c2586trr
noncomputable def c2586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c2586tl c2586tr
noncomputable def c2586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2586t⟩
theorem c2586tlll_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586tlll.values = true := by
  decide +kernel
theorem c2586tllr_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586tllr.values = true := by
  decide +kernel
theorem c2586tll_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2586tlll c2586tllr (by decide +kernel) c2586tlll_closed c2586tllr_closed
theorem c2586tlrl_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586tlrl.values = true := by
  decide +kernel
theorem c2586tlrr_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586tlrr.values = true := by
  decide +kernel
theorem c2586tlr_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c2586tlrl c2586tlrr (by decide +kernel) c2586tlrl_closed c2586tlrr_closed
theorem c2586tl_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c2586tll c2586tlr (by decide +kernel) c2586tll_closed c2586tlr_closed
theorem c2586trll_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586trll.values = true := by
  decide +kernel
theorem c2586trlr_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586trlr.values = true := by
  decide +kernel
theorem c2586trl_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c2586trll c2586trlr (by decide +kernel) c2586trll_closed c2586trlr_closed
theorem c2586trrl_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586trrl.values = true := by
  decide +kernel
theorem c2586trrr_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586trrr.values = true := by
  decide +kernel
theorem c2586trr_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245967) c2586trrl c2586trrr (by decide +kernel) c2586trrl_closed c2586trrr_closed
theorem c2586tr_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c2586trl c2586trr (by decide +kernel) c2586trl_closed c2586trr_closed
theorem c2586t_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c2586tl c2586tr (by decide +kernel) c2586tl_closed c2586tr_closed
noncomputable def c2586 : VerifiedNonhalting4 := ⟨c2586M,
  GhostNGram.check_neverHalts c2586M c2586S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2586t_closed)⟩
noncomputable def c2587M : Machine 4 := unpackMachine4 11081445217
noncomputable def c2587tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccb303200cc8c0f1000c0c031003c4ccf1
noncomputable def c2587tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3333cc0cf0333f330e0c03b300e0cc380cf3
noncomputable def c2587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c2587tl c2587tr
noncomputable def c2587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2587t⟩
theorem c2587tl_closed : every (GhostNGram.checkLocal c2587M c2587S 2) c2587tl.values = true := by
  decide +kernel
theorem c2587tr_closed : every (GhostNGram.checkLocal c2587M c2587S 2) c2587tr.values = true := by
  decide +kernel
theorem c2587t_closed : every (GhostNGram.checkLocal c2587M c2587S 2) c2587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c2587tl c2587tr (by decide +kernel) c2587tl_closed c2587tr_closed
noncomputable def c2587 : VerifiedNonhalting4 := ⟨c2587M,
  GhostNGram.check_neverHalts c2587M c2587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2587t_closed)⟩
noncomputable def c2588M : Machine 4 := unpackMachine4 11145445217
noncomputable def c2588tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f20f3c803320ccc80f3203cc400f1000c0c03100cc73032
noncomputable def c2588tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3cc0cf0333c03cf033cc330f0ffc8300e030383f0f
noncomputable def c2588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2588tl c2588tr
noncomputable def c2588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2588t⟩
theorem c2588tl_closed : every (GhostNGram.checkLocal c2588M c2588S 2) c2588tl.values = true := by
  decide +kernel
theorem c2588tr_closed : every (GhostNGram.checkLocal c2588M c2588S 2) c2588tr.values = true := by
  decide +kernel
theorem c2588t_closed : every (GhostNGram.checkLocal c2588M c2588S 2) c2588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2588tl c2588tr (by decide +kernel) c2588tl_closed c2588tr_closed
noncomputable def c2588 : VerifiedNonhalting4 := ⟨c2588M,
  GhostNGram.check_neverHalts c2588M c2588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2588t_closed)⟩
noncomputable def c2589M : Machine 4 := unpackMachine4 11273461217
noncomputable def c2589tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x2a26874219505a95c0001e5417257000079504014c8501e22500001765f3854532242141a1d00001765354e400000000c5010053000001405c95c000005010001505d97cc00000000003000000101c90c00000e417653280005505d97cc000001c90c501
noncomputable def c2589tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x4214070214c1400001c0a5705000007020153214178995532242141a5d00e2a14178994000e41764a7d00001765f3955a95c850865417257214219504a89a850865416a57074219505c95c1d0865413226a14219504e2a242141a5d
noncomputable def c2589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 220564237608257) c2589tll c2589tlr
noncomputable def c2589trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x2572542141c8695c9401d0721a26a542141c8695c95085085ca57250074217289a95085085ca26a500741c8654c8908505da8e2a24214176a14c8908505da80005007421320001501c9303a572500001c1e0005505d9313a26a500742172
noncomputable def c2589trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1c95c850850973226a1421425da95c85085097725707421425cc89a1d0850976a5707421425ca89a85085097015321417662c038a8505d98b005321417662dc95c0001d017005300007405da95c0001d017000007421405ca89a1d085097
noncomputable def c2589tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2231486723) c2589trl c2589trr
noncomputable def c2589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21474839566) c2589tl c2589tr
noncomputable def c2589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x8508474214176614174214001d04072614070001c0000), (unpackWindows 16 3 6 0x95c9626a554c88532238a89c95c6a570c89a2a268001500038054c00530038a000140000), c2589t⟩
theorem c2589tll_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589tll.values = true := by
  decide +kernel
theorem c2589tlr_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589tlr.values = true := by
  decide +kernel
theorem c2589tl_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 220564237608257) c2589tll c2589tlr (by decide +kernel) c2589tll_closed c2589tlr_closed
theorem c2589trl_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589trl.values = true := by
  decide +kernel
theorem c2589trr_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589trr.values = true := by
  decide +kernel
theorem c2589tr_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2231486723) c2589trl c2589trr (by decide +kernel) c2589trl_closed c2589trr_closed
theorem c2589t_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21474839566) c2589tl c2589tr (by decide +kernel) c2589tl_closed c2589tr_closed
noncomputable def c2589 : VerifiedNonhalting4 := ⟨c2589M,
  GhostNGram.check_neverHalts c2589M c2589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2589t_closed)⟩
noncomputable def c2590M : Machine 4 := unpackMachine4 11273469217
noncomputable def c2590tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15aa1dd9eb956a8001fae69da0007eb90155971f4940001d23281000199dd85400066778b1a7680000a04008bb33ba801540000a04002bb33ba80000000060000038e91800018ecceea00000003281
noncomputable def c2590tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd53a000287bb4e8000a1e000a000143bb4280003820000ecb8e08002b8e950e045597675341151dd9d4d03159767534000667764556a99767ae69da65d9eb903147767534aa28000382
noncomputable def c2590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2876048776889) c2590tll c2590tlr
noncomputable def c2590trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd53a03ba99bb4e80eea6662b403ba9980063b3355e0022eccd57a2ad00eea66d53aecbb3498ad3b2ecd28ab4ecbb34bb4e80eecd2000a03bb2ab54e80eecd22ab4ecbb34bb4ebb2ecd2
noncomputable def c2590trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x56a99765dde9da65d977756a87765ddc0c565d99eb045597667ae9da1dd977700007765c5c0550007717a768001dc5fb4ebb2ea668ab4ecba99b54ebb2ea660001971d20c05565d99eb
noncomputable def c2590tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1695768832614) c2590trl c2590trr
noncomputable def c2590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733696158238) c2590tl c2590tr
noncomputable def c2590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x65d93bb2eccdd9700ee71d3971c0038000), (unpackWindows 14 3 5 0x3b4eea9d8ab4c568aad53b456a80044006022a031402a80028000), c2590t⟩
theorem c2590tll_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590tll.values = true := by
  decide +kernel
theorem c2590tlr_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590tlr.values = true := by
  decide +kernel
theorem c2590tl_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2876048776889) c2590tll c2590tlr (by decide +kernel) c2590tll_closed c2590tlr_closed
theorem c2590trl_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590trl.values = true := by
  decide +kernel
theorem c2590trr_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590trr.values = true := by
  decide +kernel
theorem c2590tr_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1695768832614) c2590trl c2590trr (by decide +kernel) c2590trl_closed c2590trr_closed
theorem c2590t_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733696158238) c2590tl c2590tr (by decide +kernel) c2590tl_closed c2590tr_closed
noncomputable def c2590 : VerifiedNonhalting4 := ⟨c2590M,
  GhostNGram.check_neverHalts c2590M c2590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2590t_closed)⟩
noncomputable def c2591M : Machine 4 := unpackMachine4 11273493217
noncomputable def c2591tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd03334ccf1303c40cf103fc403f0300c43330000c00330cccc000f1
noncomputable def c2591tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf3333c0cf3ccc3833ce3033c300ecc0383332cc0c80332cccc8330e
noncomputable def c2591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c2591tl c2591tr
noncomputable def c2591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 4 3 2 0xcc3300), c2591t⟩
theorem c2591tl_closed : every (GhostNGram.checkLocal c2591M c2591S 2) c2591tl.values = true := by
  decide +kernel
theorem c2591tr_closed : every (GhostNGram.checkLocal c2591M c2591S 2) c2591tr.values = true := by
  decide +kernel
theorem c2591t_closed : every (GhostNGram.checkLocal c2591M c2591S 2) c2591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c2591tl c2591tr (by decide +kernel) c2591tl_closed c2591tr_closed
noncomputable def c2591 : VerifiedNonhalting4 := ⟨c2591M,
  GhostNGram.check_neverHalts c2591M c2591S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2591t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c2592M : Machine 4 := unpackMachine4 11273501217
noncomputable def c2592tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x32150e6ce487400006dd0c50100001b757140400001c90c501521500000140400000000c50100001b2431404c30c39b7573000030e6dd5cc0030c39b7573000000e6dd0c0000000000030000000e1c90c00000039b2430000000e6dd5cc0014a00000501
noncomputable def c2592tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x30c30739184e4000c3874613900c30739184e4c8540001e13900c31b75764c4c30c6dd5d93152150000784e400006dd5d93100c64e6de64a4c31939b7992900014e6de64a4014a1ce6de2500529b39b789400053877992900064e6de64a4000c6dd5d931
noncomputable def c2592tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1419165949477) c2592tlll c2592tllr
noncomputable def c2592tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1928739b79d4c85439b3926d00528739b79d4c3216ce4995130c847392654403216ce499513215001ce49b548546ce6e13952150739b84e4c8546ce6e13930c30e6d184e4c30c6ce4613900030e6d184e4030c39b4613932150739b84e403211ce49951
noncomputable def c2592tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x39b39b328548400005078000500739b2a00000744e3058000539b24a0e00014e6dd283800006d138c16000140000283a15050000070200000e6ce1c08c64a6ce6de7500529b39b79d4064a6ce6de7514a1400001c08000538724a0e
noncomputable def c2592tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 218021614771829) c2592tlrl c2592tlrr
noncomputable def c2592tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 3351901397305) c2592tll c2592tlr
noncomputable def c2592trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x30c84e6ce6d4a152100739b5200c84e6ce6d48032100739b523216401ce4528c85939b3914a30c8401ce6d4803216ce6d44600c84739b5118c3211ce6d44630c8401ce5118030c39b39b3230c30e6ce6cc803216ce1d44630c84e6ce5118c3216ce6d446
noncomputable def c2592trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1965b39b45e8c6591ce6d17a00565b39b45e801591ce6d17a85484e6ce51b801596ce1d17a01964739b45e8c30c6d138c6600031b44e3198030c6d138c6630c64e6dd2978000539b74a5e00064e6dd2978031939b74a5e00001b44e319a15210073946e
noncomputable def c2592trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 586182399597394) c2592trll c2592trlr
noncomputable def c2592trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x30c847391399c000538744e6700c847391399c030c6ce6dd3300001b39b74cc000c6ce6dd3330c31b39b74cd48540001ce17005280007385cc8540001ce1700001b387240c000c39138c8600c30e44e3218c30c39138c8600001b39b240c00001ce6ce17
noncomputable def c2592trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x148546ce6ce8730c31b39b3a1cc8546ce6ce8700031b39b3a1cc8541ce6ce8752150739b3a1c030c6ce6ce8700c30739b3a1cc31939b44e6700030739b3a1c001939b44e6730c85b391399c000539b44e6700c64e6d1399cc30c1ce6ce87
noncomputable def c2592trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 3442095705703) c2592trrl c2592trrr
noncomputable def c2592tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 218087381455226) c2592trl c2592trr
noncomputable def c2592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 52507679538) c2592tl c2592tr
noncomputable def c2592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 6 0x39b75b39b1ce6ce6d16ce44739138744e6ce00738e6c938725b3870001c0000), (unpackWindows 14 3 6 0x85484c32100c84c31900c64001952150c85430c30030c00030014a000140000), c2592t⟩
theorem c2592tlll_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592tlll.values = true := by
  decide +kernel
theorem c2592tllr_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592tllr.values = true := by
  decide +kernel
theorem c2592tll_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1419165949477) c2592tlll c2592tllr (by decide +kernel) c2592tlll_closed c2592tllr_closed
theorem c2592tlrl_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592tlrl.values = true := by
  decide +kernel
theorem c2592tlrr_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592tlrr.values = true := by
  decide +kernel
theorem c2592tlr_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 218021614771829) c2592tlrl c2592tlrr (by decide +kernel) c2592tlrl_closed c2592tlrr_closed
theorem c2592tl_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 3351901397305) c2592tll c2592tlr (by decide +kernel) c2592tll_closed c2592tlr_closed
theorem c2592trll_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592trll.values = true := by
  decide +kernel
theorem c2592trlr_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592trlr.values = true := by
  decide +kernel
theorem c2592trl_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 586182399597394) c2592trll c2592trlr (by decide +kernel) c2592trll_closed c2592trlr_closed
theorem c2592trrl_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592trrl.values = true := by
  decide +kernel
theorem c2592trrr_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592trrr.values = true := by
  decide +kernel
theorem c2592trr_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 3442095705703) c2592trrl c2592trrr (by decide +kernel) c2592trrl_closed c2592trrr_closed
theorem c2592tr_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 218087381455226) c2592trl c2592trr (by decide +kernel) c2592trl_closed c2592trr_closed
theorem c2592t_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 52507679538) c2592tl c2592tr (by decide +kernel) c2592tl_closed c2592tr_closed
noncomputable def c2592 : VerifiedNonhalting4 := ⟨c2592M,
  GhostNGram.check_neverHalts c2592M c2592S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2592t_closed)⟩
noncomputable def c2593M : Machine 4 := unpackMachine4 11273509217
noncomputable def c2593t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf033ccc0cf0c03803320ccc833ce333340ff130334c031000c003f0003c73032
noncomputable def c2593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c2593t⟩
theorem c2593t_closed : every (GhostNGram.checkLocal c2593M c2593S 2) c2593t.values = true := by
  decide +kernel
noncomputable def c2593 : VerifiedNonhalting4 := ⟨c2593M,
  GhostNGram.check_neverHalts c2593M c2593S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2593t_closed)⟩
noncomputable def c2594M : Machine 4 := unpackMachine4 11273541217
noncomputable def c2594tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x555d87ca50000748ca04aacb2ec99d2ab30bb26769ba00002810000000060000030e918001540000a040000003281
noncomputable def c2594tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1599dd97db19ee8765f6c69ba1d97db1565d765f6c55999d97db19ee8001f6c69ba0007db1565c765f6c5dba1d97db1
noncomputable def c2594tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2042793852337) c2594tlll c2594tllr
noncomputable def c2594tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x27ba5d97dc1a6e9785f6c67ba1d97dc1a6e8765f705dba5e17db19ee9765f6c69ba5d97db15667785f6c67ba5e17db1
noncomputable def c2594tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa03b2ea8002b0e950edd36000287800042ec3822a8a0000e0b74280003820000cbb0e08002800050e
noncomputable def c2594tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2867525680577) c2594tlrl c2594tlrr
noncomputable def c2594tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2042891959729) c2594tll c2594tlr
noncomputable def c2594trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32ed80eca5ecbb6cbb2f4b33db2ecbd2dd36cbb2f4b33d80ecbd22ab2cbb2ee8aacb2ec74ecbb603b2f4b74d80ecbd2
noncomputable def c2594trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xccf6cbc297b33dc2eca5edd370bb297b74db2eca5edd3603b297b2edb2eca5eccf6cbb297b2edc2eca5e
noncomputable def c2594trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3521203063390) c2594trll c2594trlr
noncomputable def c2594trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15971d9766f0000765d85c0005e176170155765e19e7ba00076170001761d20c055000761776e8001d85e9ba0007617
noncomputable def c2594trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa6e9765d9bddba5d9766f9ee9765d9bd5975d9766f76e8765d9be7ba1d9766fa6e8765d9bd599dd9766f
noncomputable def c2594trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1484344882799) c2594trrl c2594trrr
noncomputable def c2594tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3800428382814) c2594trl c2594trr
noncomputable def c2594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724503466) c2594tl c2594tr
noncomputable def c2594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1785eecb9d9765e10bb197600ec61d3761c0038000), (unpackWindows 12 3 5 0xdd3799ef2ed9559a6e93dd1dba2b33565c02a80028000), c2594t⟩
theorem c2594tlll_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594tlll.values = true := by
  decide +kernel
theorem c2594tllr_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594tllr.values = true := by
  decide +kernel
theorem c2594tll_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2042793852337) c2594tlll c2594tllr (by decide +kernel) c2594tlll_closed c2594tllr_closed
theorem c2594tlrl_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594tlrl.values = true := by
  decide +kernel
theorem c2594tlrr_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594tlrr.values = true := by
  decide +kernel
theorem c2594tlr_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2867525680577) c2594tlrl c2594tlrr (by decide +kernel) c2594tlrl_closed c2594tlrr_closed
theorem c2594tl_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2042891959729) c2594tll c2594tlr (by decide +kernel) c2594tll_closed c2594tlr_closed
theorem c2594trll_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594trll.values = true := by
  decide +kernel
theorem c2594trlr_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594trlr.values = true := by
  decide +kernel
theorem c2594trl_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3521203063390) c2594trll c2594trlr (by decide +kernel) c2594trll_closed c2594trlr_closed
theorem c2594trrl_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594trrl.values = true := by
  decide +kernel
theorem c2594trrr_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594trrr.values = true := by
  decide +kernel
theorem c2594trr_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1484344882799) c2594trrl c2594trrr (by decide +kernel) c2594trrl_closed c2594trrr_closed
theorem c2594tr_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3800428382814) c2594trl c2594trr (by decide +kernel) c2594trl_closed c2594trr_closed
theorem c2594t_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724503466) c2594tl c2594tr (by decide +kernel) c2594tl_closed c2594tr_closed
noncomputable def c2594 : VerifiedNonhalting4 := ⟨c2594M,
  GhostNGram.check_neverHalts c2594M c2594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2594t_closed)⟩
noncomputable def c2595M : Machine 4 := unpackMachine4 11273549217
noncomputable def c2595tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0c80ff1303f4ccfd003c4c0f1000c003f0300c4ccf1
noncomputable def c2595tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333c0cf33033c0ccfcc03b330e0cccb33320c03833ce
noncomputable def c2595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2595tl c2595tr
noncomputable def c2595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 4 3 2 0xcc3300), c2595t⟩
theorem c2595tl_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595tl.values = true := by
  decide +kernel
theorem c2595tr_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595tr.values = true := by
  decide +kernel
theorem c2595t_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2595tl c2595tr (by decide +kernel) c2595tl_closed c2595tr_closed
noncomputable def c2595 : VerifiedNonhalting4 := ⟨c2595M,
  GhostNGram.check_neverHalts c2595M c2595S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2595t_closed)⟩
noncomputable def c2596M : Machine 4 := unpackMachine4 11273573217
noncomputable def c2596tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccfd30ff400f103fc4c0fd03fc03ff0000c003f00cfc0c031
noncomputable def c2596tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c3fce033ccc0cf0ccc8300e33ff7303200cc833ce
noncomputable def c2596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2596tl c2596tr
noncomputable def c2596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2596t⟩
theorem c2596tl_closed : every (GhostNGram.checkLocal c2596M c2596S 2) c2596tl.values = true := by
  decide +kernel
theorem c2596tr_closed : every (GhostNGram.checkLocal c2596M c2596S 2) c2596tr.values = true := by
  decide +kernel
theorem c2596t_closed : every (GhostNGram.checkLocal c2596M c2596S 2) c2596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2596tl c2596tr (by decide +kernel) c2596tl_closed c2596tr_closed
noncomputable def c2596 : VerifiedNonhalting4 := ⟨c2596M,
  GhostNGram.check_neverHalts c2596M c2596S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2596t_closed)⟩
noncomputable def c2597M : Machine 4 := unpackMachine4 11273581217
noncomputable def c2597tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x87687767ae6f781dd9eb967687767ae69da0007eb96768001fae61da0007eb901587767ae405565c7da50000748ca04b783b2e99da7680000a0400000001800000e3a460005500002810000000ca04002b8fbba9
noncomputable def c2597tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb7bbb2ecc2000a03bb2a8002bb2ecb2000ae3a54380003b2e382000a000143bb4e8000a1e2a8a0000e0a9da65d9eb9016f974ef059da65d9eb901599767ae6f7865d9eb987699767ae7b428000382
noncomputable def c2597tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2876048776889) c2597tll c2597tlr
noncomputable def c2597trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x154001dc5c05be5c786e0001971d20ef0ebb2ea66ed3a03ba998acebb2ea66ed3aecba998ace80eea66ed3aecbb348002bb2e65e2b3aecbb348ace80eecd2bc3a03bb34bb4e80eecd2bc3aecbb34af0e80eea66
noncomputable def c2597trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x29da65d977767699765dde1da65d977701599765dde1da1dd9777a7687765ddef7865d9777bde07765ddc05be5d975f01587765ddc0001dd97178768001dc5e9da000771700019765c5d9da1dd9777
noncomputable def c2597tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1776505878295) c2597trl c2597trr
noncomputable def c2597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789128079438) c2597tl c2597tr
noncomputable def c2597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcbb27765d9700ee71d3971c0038000), (unpackWindows 13 3 5 0x769dbc3a5674b7b80b7a7690ed19da5ef0015802a80028000), c2597t⟩
theorem c2597tll_closed : every (GhostNGram.checkLocal c2597M c2597S 2) c2597tll.values = true := by
  decide +kernel
theorem c2597tlr_closed : every (GhostNGram.checkLocal c2597M c2597S 2) c2597tlr.values = true := by
  decide +kernel
theorem c2597tl_closed : every (GhostNGram.checkLocal c2597M c2597S 2) c2597tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2876048776889) c2597tll c2597tlr (by decide +kernel) c2597tll_closed c2597tlr_closed
theorem c2597trl_closed : every (GhostNGram.checkLocal c2597M c2597S 2) c2597trl.values = true := by
  decide +kernel
theorem c2597trr_closed : every (GhostNGram.checkLocal c2597M c2597S 2) c2597trr.values = true := by
  decide +kernel
theorem c2597tr_closed : every (GhostNGram.checkLocal c2597M c2597S 2) c2597tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1776505878295) c2597trl c2597trr (by decide +kernel) c2597trl_closed c2597trr_closed
theorem c2597t_closed : every (GhostNGram.checkLocal c2597M c2597S 2) c2597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789128079438) c2597tl c2597tr (by decide +kernel) c2597tl_closed c2597tr_closed
noncomputable def c2597 : VerifiedNonhalting4 := ⟨c2597M,
  GhostNGram.check_neverHalts c2597M c2597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2597t_closed)⟩
noncomputable def c2598M : Machine 4 := unpackMachine4 11273589217
noncomputable def c2598tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303200cc8ccfd30ff4cffd003c40ff1000c003f0300c4c0fd
noncomputable def c2598tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c0cf33033c0ccf0c03833ce03cc833f20ffc83fce
noncomputable def c2598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c2598tl c2598tr
noncomputable def c2598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2598t⟩
theorem c2598tl_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598tl.values = true := by
  decide +kernel
theorem c2598tr_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598tr.values = true := by
  decide +kernel
theorem c2598t_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c2598tl c2598tr (by decide +kernel) c2598tl_closed c2598tr_closed
noncomputable def c2598 : VerifiedNonhalting4 := ⟨c2598M,
  GhostNGram.check_neverHalts c2598M c2598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2598t_closed)⟩
noncomputable def c2599M : Machine 4 := unpackMachine4 11337453217
noncomputable def c2599tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c37303200fc4c3f130034c031003c700f0000c30030c33c0c0f1
noncomputable def c2599tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333ccccfcf3380cf33033c30cecc338300e0cccb3332cc0383cce
noncomputable def c2599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2599tl c2599tr
noncomputable def c2599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2599t⟩
theorem c2599tl_closed : every (GhostNGram.checkLocal c2599M c2599S 2) c2599tl.values = true := by
  decide +kernel
theorem c2599tr_closed : every (GhostNGram.checkLocal c2599M c2599S 2) c2599tr.values = true := by
  decide +kernel
theorem c2599t_closed : every (GhostNGram.checkLocal c2599M c2599S 2) c2599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2599tl c2599tr (by decide +kernel) c2599tl_closed c2599tr_closed
noncomputable def c2599 : VerifiedNonhalting4 := ⟨c2599M,
  GhostNGram.check_neverHalts c2599M c2599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2599t_closed)⟩
noncomputable def c2600M : Machine 4 := unpackMachine4 11337493217
noncomputable def c2600tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf130cc4cf31300c43f30cfcc0cc310ccc33c3000cc33030000c030300f0c33330
noncomputable def c2600tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcd33334c3cd30334cf0d003340ccd33034cff13003403f1033c4ccf130fc4c30d
noncomputable def c2600tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c2600tll c2600tlr
noncomputable def c2600trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330e0f03b3c0e0c03b33f2cffcb300ecc3c83f32cfcc83332cf0c80332ccccb3cf2
noncomputable def c2600trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3ccfcf0333c0cf33033ccccfccf383ccecf33830ce0fc3b3f0ecc33b3fce
noncomputable def c2600tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c2600trl c2600trr
noncomputable def c2600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2600tl c2600tr
noncomputable def c2600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2600t⟩
theorem c2600tll_closed : every (GhostNGram.checkLocal c2600M c2600S 2) c2600tll.values = true := by
  decide +kernel
theorem c2600tlr_closed : every (GhostNGram.checkLocal c2600M c2600S 2) c2600tlr.values = true := by
  decide +kernel
theorem c2600tl_closed : every (GhostNGram.checkLocal c2600M c2600S 2) c2600tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c2600tll c2600tlr (by decide +kernel) c2600tll_closed c2600tlr_closed
theorem c2600trl_closed : every (GhostNGram.checkLocal c2600M c2600S 2) c2600trl.values = true := by
  decide +kernel
theorem c2600trr_closed : every (GhostNGram.checkLocal c2600M c2600S 2) c2600trr.values = true := by
  decide +kernel
theorem c2600tr_closed : every (GhostNGram.checkLocal c2600M c2600S 2) c2600tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c2600trl c2600trr (by decide +kernel) c2600trl_closed c2600trr_closed
theorem c2600t_closed : every (GhostNGram.checkLocal c2600M c2600S 2) c2600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2600tl c2600tr (by decide +kernel) c2600tl_closed c2600tr_closed
noncomputable def c2600 : VerifiedNonhalting4 := ⟨c2600M,
  GhostNGram.check_neverHalts c2600M c2600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2600t_closed)⟩
noncomputable def c2601M : Machine 4 := unpackMachine4 11337573217
noncomputable def c2601tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303f4ccfd300f403f103fc4c33d300c40ff00ffc03cf0000c030f00cfc000f1
noncomputable def c2601tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033c0ccf0ff383cce0cf380cf30c03803320ccc8cffd30ff40ffdcc0c830ce
noncomputable def c2601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2601tl c2601tr
noncomputable def c2601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2601t⟩
theorem c2601tl_closed : every (GhostNGram.checkLocal c2601M c2601S 2) c2601tl.values = true := by
  decide +kernel
theorem c2601tr_closed : every (GhostNGram.checkLocal c2601M c2601S 2) c2601tr.values = true := by
  decide +kernel
theorem c2601t_closed : every (GhostNGram.checkLocal c2601M c2601S 2) c2601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2601tl c2601tr (by decide +kernel) c2601tl_closed c2601tr_closed
noncomputable def c2601 : VerifiedNonhalting4 := ⟨c2601M,
  GhostNGram.check_neverHalts c2601M c2601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2601t_closed)⟩
noncomputable def c2602M : Machine 4 := unpackMachine4 11401445217
noncomputable def c2602t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cf0333c0cf303fc8300e03fcc03320ccc800f1000c0c031cc0c803f2
noncomputable def c2602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2602t⟩
theorem c2602t_closed : every (GhostNGram.checkLocal c2602M c2602S 2) c2602t.values = true := by
  decide +kernel
noncomputable def c2602 : VerifiedNonhalting4 := ⟨c2602M,
  GhostNGram.check_neverHalts c2602M c2602S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2602t_closed)⟩
noncomputable def c2603M : Machine 4 := unpackMachine4 11465445217
noncomputable def c2603t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033c0ccf033cc03f303fcc03320ccc800f1000c0c031cc0c8300e
noncomputable def c2603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2603t⟩
theorem c2603t_closed : every (GhostNGram.checkLocal c2603M c2603S 2) c2603t.values = true := by
  decide +kernel
noncomputable def c2603 : VerifiedNonhalting4 := ⟨c2603M,
  GhostNGram.check_neverHalts c2603M c2603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2603t_closed)⟩
noncomputable def c2604M : Machine 4 := unpackMachine4 11593453217
noncomputable def c2604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c0c40f100c00f0c3c30f1
noncomputable def c2604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cf03fc0c0cff33830330c8c0e333b303
noncomputable def c2604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2604tl c2604tr
noncomputable def c2604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2604t⟩
theorem c2604tl_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604tl.values = true := by
  decide +kernel
theorem c2604tr_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604tr.values = true := by
  decide +kernel
theorem c2604t_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2604tl c2604tr (by decide +kernel) c2604tl_closed c2604tr_closed
noncomputable def c2604 : VerifiedNonhalting4 := ⟨c2604M,
  GhostNGram.check_neverHalts c2604M c2604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2604t_closed)⟩
noncomputable def c2605M : Machine 4 := unpackMachine4 11593477217
noncomputable def c2605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff1c0343f1cfc4ff1c0c40f100c00f0c3c30f1
noncomputable def c2605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cf03fc0c0cf000c3033038ccef33b303
noncomputable def c2605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2605tl c2605tr
noncomputable def c2605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2605t⟩
theorem c2605tl_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605tl.values = true := by
  decide +kernel
theorem c2605tr_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605tr.values = true := by
  decide +kernel
theorem c2605t_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2605tl c2605tr (by decide +kernel) c2605tl_closed c2605tr_closed
noncomputable def c2605 : VerifiedNonhalting4 := ⟨c2605M,
  GhostNGram.check_neverHalts c2605M c2605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2605t_closed)⟩
noncomputable def c2606M : Machine 4 := unpackMachine4 11593509217
noncomputable def c2606tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c7cf103c7031ccc70f10fc00f0c3c033000c3030ccc33f0
noncomputable def c2606tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc8c0efccbc323cc8cf2cf3730dc337ff1cfc4ff1c034c32
noncomputable def c2606tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2606tll c2606tlr
noncomputable def c2606trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0ff030c0cc03f00f303000cfceff38cce3c3bf0ef33b003
noncomputable def c2606trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3cccf033f0cff33f30f3c3fc0fc03cc0f0c3ff0f
noncomputable def c2606tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2606trl c2606trr
noncomputable def c2606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2606tl c2606tr
noncomputable def c2606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2606t⟩
theorem c2606tll_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606tll.values = true := by
  decide +kernel
theorem c2606tlr_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606tlr.values = true := by
  decide +kernel
theorem c2606tl_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2606tll c2606tlr (by decide +kernel) c2606tll_closed c2606tlr_closed
theorem c2606trl_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606trl.values = true := by
  decide +kernel
theorem c2606trr_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606trr.values = true := by
  decide +kernel
theorem c2606tr_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2606trl c2606trr (by decide +kernel) c2606trl_closed c2606trr_closed
theorem c2606t_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2606tl c2606tr (by decide +kernel) c2606tl_closed c2606tr_closed
noncomputable def c2606 : VerifiedNonhalting4 := ⟨c2606M,
  GhostNGram.check_neverHalts c2606M c2606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2606t_closed)⟩
noncomputable def c2607M : Machine 4 := unpackMachine4 11593557217
noncomputable def c2607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f133c7cf1cfc703103c40f000c3030c3c30f1
noncomputable def c2607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cfcc0cf03fc0fcce300fc0e30c8c0e3338303
noncomputable def c2607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2607tl c2607tr
noncomputable def c2607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2607t⟩
theorem c2607tl_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607tl.values = true := by
  decide +kernel
theorem c2607tr_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607tr.values = true := by
  decide +kernel
theorem c2607t_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2607tl c2607tr (by decide +kernel) c2607tl_closed c2607tr_closed
noncomputable def c2607 : VerifiedNonhalting4 := ⟨c2607M,
  GhostNGram.check_neverHalts c2607M c2607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2607t_closed)⟩
noncomputable def c2608M : Machine 4 := unpackMachine4 11593589217
noncomputable def c2608tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c7cf103c7031ccc70f10fc00f0c3c033000c3030ccc33f0
noncomputable def c2608tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc8c0ef3c8f3233c8ff2cff733dc3f7ff1cfc4ff1c0f4c32
noncomputable def c2608tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2608tll c2608tlr
noncomputable def c2608trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0ff030c0cc03f00f303000cfceff38cce3c3bf0ef33b003
noncomputable def c2608trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf033f0cfcf3f30f3c3fc0fc03cc0f0c3ff0f
noncomputable def c2608tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2608trl c2608trr
noncomputable def c2608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2608tl c2608tr
noncomputable def c2608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2608t⟩
theorem c2608tll_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608tll.values = true := by
  decide +kernel
theorem c2608tlr_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608tlr.values = true := by
  decide +kernel
theorem c2608tl_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2608tll c2608tlr (by decide +kernel) c2608tll_closed c2608tlr_closed
theorem c2608trl_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608trl.values = true := by
  decide +kernel
theorem c2608trr_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608trr.values = true := by
  decide +kernel
theorem c2608tr_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2608trl c2608trr (by decide +kernel) c2608trl_closed c2608trr_closed
theorem c2608t_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2608tl c2608tr (by decide +kernel) c2608tl_closed c2608tr_closed
noncomputable def c2608 : VerifiedNonhalting4 := ⟨c2608M,
  GhostNGram.check_neverHalts c2608M c2608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2608t_closed)⟩
noncomputable def c2609M : Machine 4 := unpackMachine4 11657445217
noncomputable def c2609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33c303cc0cf03c3c4c3200c303103c4c0e
noncomputable def c2609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2609t⟩
theorem c2609t_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609t.values = true := by
  decide +kernel
noncomputable def c2609 : VerifiedNonhalting4 := ⟨c2609M,
  GhostNGram.check_neverHalts c2609M c2609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2609t_closed)⟩
noncomputable def c2610M : Machine 4 := unpackMachine4 11721453217
noncomputable def c2610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e30c80f2c3cb0f100c303103c400d
noncomputable def c2610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfcf0cfc3033cf03c338303cc0c3c3
noncomputable def c2610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2610tl c2610tr
noncomputable def c2610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2610t⟩
theorem c2610tl_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610tl.values = true := by
  decide +kernel
theorem c2610tr_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610tr.values = true := by
  decide +kernel
theorem c2610t_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2610tl c2610tr (by decide +kernel) c2610tl_closed c2610tr_closed
noncomputable def c2610 : VerifiedNonhalting4 := ⟨c2610M,
  GhostNGram.check_neverHalts c2610M c2610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2610t_closed)⟩
noncomputable def c2611M : Machine 4 := unpackMachine4 11721493217
noncomputable def c2611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8c0e0034c3203cb0f133c703100c303003c7cf1
noncomputable def c2611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cfcf0cfc3ff0cf03fc0c303033b0cecc0c3c3
noncomputable def c2611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2611tl c2611tr
noncomputable def c2611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2611t⟩
theorem c2611tl_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611tl.values = true := by
  decide +kernel
theorem c2611tr_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611tr.values = true := by
  decide +kernel
theorem c2611t_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2611tl c2611tr (by decide +kernel) c2611tl_closed c2611tr_closed
noncomputable def c2611 : VerifiedNonhalting4 := ⟨c2611M,
  GhostNGram.check_neverHalts c2611M c2611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2611t_closed)⟩
noncomputable def c2612M : Machine 4 := unpackMachine4 11913445237
noncomputable def c2612tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1300c400f1303c40c0c000c00330c0cc0cc0c
noncomputable def c2612tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033c3303ccc0c330ecc0c8300ecc03b330e
noncomputable def c2612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2612tl c2612tr
noncomputable def c2612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2612t⟩
theorem c2612tl_closed : every (GhostNGram.checkLocal c2612M c2612S 2) c2612tl.values = true := by
  decide +kernel
theorem c2612tr_closed : every (GhostNGram.checkLocal c2612M c2612S 2) c2612tr.values = true := by
  decide +kernel
theorem c2612t_closed : every (GhostNGram.checkLocal c2612M c2612S 2) c2612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2612tl c2612tr (by decide +kernel) c2612tl_closed c2612tr_closed
noncomputable def c2612 : VerifiedNonhalting4 := ⟨c2612M,
  GhostNGram.check_neverHalts c2612M c2612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2612t_closed)⟩
noncomputable def c2613M : Machine 4 := unpackMachine4 11913445257
noncomputable def c2613tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc3cb3f320c3cb3c32003c73032cccc80f3100cc4c331300c40030030c00c0c330c4cf31
noncomputable def c2613tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f3cc3cf03f3ccccf0fc0cc0cf00f3c33030c0383c0e0ffcb3cf20cfcb33f2cffc80f03
noncomputable def c2613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c2613tl c2613tr
noncomputable def c2613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2613t⟩
theorem c2613tl_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613tl.values = true := by
  decide +kernel
theorem c2613tr_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613tr.values = true := by
  decide +kernel
theorem c2613t_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c2613tl c2613tr (by decide +kernel) c2613tl_closed c2613tr_closed
noncomputable def c2613 : VerifiedNonhalting4 := ⟨c2613M,
  GhostNGram.check_neverHalts c2613M c2613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2613t_closed)⟩
noncomputable def c2614M : Machine 4 := unpackMachine4 11913445297
noncomputable def c2614tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f32cc3cb3c32003c73032cccc8cc3130cc40c0c000c00c30300c4cf31
noncomputable def c2614tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf0fc0cc0cf3333c03030cc0c300eccfcb3ff20f0380f03
noncomputable def c2614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c2614tl c2614tr
noncomputable def c2614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2614t⟩
theorem c2614tl_closed : every (GhostNGram.checkLocal c2614M c2614S 2) c2614tl.values = true := by
  decide +kernel
theorem c2614tr_closed : every (GhostNGram.checkLocal c2614M c2614S 2) c2614tr.values = true := by
  decide +kernel
theorem c2614t_closed : every (GhostNGram.checkLocal c2614M c2614S 2) c2614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c2614tl c2614tr (by decide +kernel) c2614tl_closed c2614tr_closed
noncomputable def c2614 : VerifiedNonhalting4 := ⟨c2614M,
  GhostNGram.check_neverHalts c2614M c2614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2614t_closed)⟩
noncomputable def c2615M : Machine 4 := unpackMachine4 11913445337
noncomputable def c2615tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33332cfcc800f1cc0cb3c32330c4c331000c00c0c300c4cf31
noncomputable def c2615tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cf33f3c3f033033ccccf0c0383c0ecf3cb33f2cffc83303
noncomputable def c2615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2615tl c2615tr
noncomputable def c2615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2615t⟩
theorem c2615tl_closed : every (GhostNGram.checkLocal c2615M c2615S 2) c2615tl.values = true := by
  decide +kernel
theorem c2615tr_closed : every (GhostNGram.checkLocal c2615M c2615S 2) c2615tr.values = true := by
  decide +kernel
theorem c2615t_closed : every (GhostNGram.checkLocal c2615M c2615S 2) c2615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2615tl c2615tr (by decide +kernel) c2615tl_closed c2615tr_closed
noncomputable def c2615 : VerifiedNonhalting4 := ⟨c2615M,
  GhostNGram.check_neverHalts c2615M c2615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2615t_closed)⟩
noncomputable def c2616M : Machine 4 := unpackMachine4 11913445357
noncomputable def c2616tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0cb3332cc0c800f10c0c83c3230cc4c031330c40c0c000c00c30000c4cf31
noncomputable def c2616tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3ccfcf3033c3f030033ccccf00c0c300e0f03b33f2cc3cb3cf2cffc83303
noncomputable def c2616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c2616tl c2616tr
noncomputable def c2616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2616t⟩
theorem c2616tl_closed : every (GhostNGram.checkLocal c2616M c2616S 2) c2616tl.values = true := by
  decide +kernel
theorem c2616tr_closed : every (GhostNGram.checkLocal c2616M c2616S 2) c2616tr.values = true := by
  decide +kernel
theorem c2616t_closed : every (GhostNGram.checkLocal c2616M c2616S 2) c2616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c2616tl c2616tr (by decide +kernel) c2616tl_closed c2616tr_closed
noncomputable def c2616 : VerifiedNonhalting4 := ⟨c2616M,
  GhostNGram.check_neverHalts c2616M c2616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2616t_closed)⟩
noncomputable def c2617M : Machine 4 := unpackMachine4 11913445377
noncomputable def c2617tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d032810155b859d9005500002810000000ca040001e167140000000060000038e8180000158206000007616714
noncomputable def c2617tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa0001438aa2800038200010b38e095996e166b90155671f2840553ab0ca156647859ae559976166b9
noncomputable def c2617tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68170369) c2617tll c2617tlr
noncomputable def c2617trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3ab0403cc9b0dc376b326d7b0dda0001671d00caacd9d5ec2000b5821438aacc2ce91e000b0b3aaab32680f0dda
noncomputable def c2617trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x154eaf619d599761b8372ab30dc2d2d5991e1b8370001675605c00280f0b2b000b5ec2cad5996e1b837
noncomputable def c2617tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817044503) c2617trl c2617trr
noncomputable def c2617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730760462) c2617tl c2617tr
noncomputable def c2617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x1d5ef61bdc36786fb0b6e163c2d6756bd84370756003c2167560871d1671c0038000), (unpackWindows 5 3 5 0x1559566402a80028000), c2617t⟩
theorem c2617tll_closed : every (GhostNGram.checkLocal c2617M c2617S 2) c2617tll.values = true := by
  decide +kernel
theorem c2617tlr_closed : every (GhostNGram.checkLocal c2617M c2617S 2) c2617tlr.values = true := by
  decide +kernel
theorem c2617tl_closed : every (GhostNGram.checkLocal c2617M c2617S 2) c2617tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68170369) c2617tll c2617tlr (by decide +kernel) c2617tll_closed c2617tlr_closed
theorem c2617trl_closed : every (GhostNGram.checkLocal c2617M c2617S 2) c2617trl.values = true := by
  decide +kernel
theorem c2617trr_closed : every (GhostNGram.checkLocal c2617M c2617S 2) c2617trr.values = true := by
  decide +kernel
theorem c2617tr_closed : every (GhostNGram.checkLocal c2617M c2617S 2) c2617tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817044503) c2617trl c2617trr (by decide +kernel) c2617trl_closed c2617trr_closed
theorem c2617t_closed : every (GhostNGram.checkLocal c2617M c2617S 2) c2617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730760462) c2617tl c2617tr (by decide +kernel) c2617tl_closed c2617tr_closed
noncomputable def c2617 : VerifiedNonhalting4 := ⟨c2617M,
  GhostNGram.check_neverHalts c2617M c2617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2617t_closed)⟩
noncomputable def c2618M : Machine 4 := unpackMachine4 11913445397
noncomputable def c2618tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfccb30f2cc0cb3c32cccc8c33133cc4c031000c00c0c330c400f1
noncomputable def c2618tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cf33f3c3f033033ccccf0f0380003ccfcb3ff20c0383303
noncomputable def c2618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c2618tl c2618tr
noncomputable def c2618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2618t⟩
theorem c2618tl_closed : every (GhostNGram.checkLocal c2618M c2618S 2) c2618tl.values = true := by
  decide +kernel
theorem c2618tr_closed : every (GhostNGram.checkLocal c2618M c2618S 2) c2618tr.values = true := by
  decide +kernel
theorem c2618t_closed : every (GhostNGram.checkLocal c2618M c2618S 2) c2618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c2618tl c2618tr (by decide +kernel) c2618tl_closed c2618tr_closed
noncomputable def c2618 : VerifiedNonhalting4 := ⟨c2618M,
  GhostNGram.check_neverHalts c2618M c2618S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2618t_closed)⟩
noncomputable def c2619M : Machine 4 := unpackMachine4 11913445457
noncomputable def c2619tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf3cb30f23c3cb3332cc0cb3c32cfcc83f310ccc4cf31330c40030030f0c03130cc400f1
noncomputable def c2619tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c33cf33f3ccccf03c3cc0cf30f3c33030f0380c033ffcb33f23cfcb3ff20c0383f03
noncomputable def c2619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c2619tl c2619tr
noncomputable def c2619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2619t⟩
theorem c2619tl_closed : every (GhostNGram.checkLocal c2619M c2619S 2) c2619tl.values = true := by
  decide +kernel
theorem c2619tr_closed : every (GhostNGram.checkLocal c2619M c2619S 2) c2619tr.values = true := by
  decide +kernel
theorem c2619t_closed : every (GhostNGram.checkLocal c2619M c2619S 2) c2619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c2619tl c2619tr (by decide +kernel) c2619tl_closed c2619tr_closed
noncomputable def c2619 : VerifiedNonhalting4 := ⟨c2619M,
  GhostNGram.check_neverHalts c2619M c2619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2619t_closed)⟩
noncomputable def c2620M : Machine 4 := unpackMachine4 11913445477
noncomputable def c2620tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccb3f320cccb3032cf0cb333233cc4cc3130cc40c3c000c00c30300c400f1
noncomputable def c2620tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3c0ccf0fc0cc0cf3333c3c0e00c0f3ff2cf3cb33f20c0383303
noncomputable def c2620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2620tl c2620tr
noncomputable def c2620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2620t⟩
theorem c2620tl_closed : every (GhostNGram.checkLocal c2620M c2620S 2) c2620tl.values = true := by
  decide +kernel
theorem c2620tr_closed : every (GhostNGram.checkLocal c2620M c2620S 2) c2620tr.values = true := by
  decide +kernel
theorem c2620t_closed : every (GhostNGram.checkLocal c2620M c2620S 2) c2620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2620tl c2620tr (by decide +kernel) c2620tl_closed c2620tr_closed
noncomputable def c2620 : VerifiedNonhalting4 := ⟨c2620M,
  GhostNGram.check_neverHalts c2620M c2620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2620t_closed)⟩
noncomputable def c2621M : Machine 4 := unpackMachine4 11913445497
noncomputable def c2621t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033c300e0cc0c00f1000c00c3c300c73032
noncomputable def c2621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c2621t⟩
theorem c2621t_closed : every (GhostNGram.checkLocal c2621M c2621S 2) c2621t.values = true := by
  decide +kernel
noncomputable def c2621 : VerifiedNonhalting4 := ⟨c2621M,
  GhostNGram.check_neverHalts c2621M c2621S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2621t_closed)⟩
noncomputable def c2622M : Machine 4 := unpackMachine4 11913445557
noncomputable def c2622tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33332cfcc800f1cc0cb3c32330c4c331000c00c3c300c4cf31
noncomputable def c2622tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cf33f3c3f033033ccccf0c0383c0ecf3cb33f2cffc83303
noncomputable def c2622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2622tl c2622tr
noncomputable def c2622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2622t⟩
theorem c2622tl_closed : every (GhostNGram.checkLocal c2622M c2622S 2) c2622tl.values = true := by
  decide +kernel
theorem c2622tr_closed : every (GhostNGram.checkLocal c2622M c2622S 2) c2622tr.values = true := by
  decide +kernel
theorem c2622t_closed : every (GhostNGram.checkLocal c2622M c2622S 2) c2622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2622tl c2622tr (by decide +kernel) c2622tl_closed c2622tr_closed
noncomputable def c2622 : VerifiedNonhalting4 := ⟨c2622M,
  GhostNGram.check_neverHalts c2622M c2622S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2622t_closed)⟩
noncomputable def c2623M : Machine 4 := unpackMachine4 11913445597
noncomputable def c2623tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf40ca040553e4faa101540000a055565e127d465597849f500000003281655927c9f5005549f27d4555927c9f5000049f27940000000060000049e818000007849e500555e127d4
noncomputable def c2623tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb27a1438aaac9f263e2a8a0000e095565ef0ac965597bc2b24002800050e55587bc2b2555600f0ac9655803c2b25556424fac95558f93eb259563e4fac96559093eb259561ef0ac9
noncomputable def c2623tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22886546081) c2623tll c2623tlr
noncomputable def c2623trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb093e4ac00280f092b0154001e05c0003e4f4030001093d00c002be4f92bab2a7bdef0aaca8007bc2ab2a03def08aaade1263e2aaa78498faaca9e1263eab2b78498faacadef7bc2
noncomputable def c2623trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15565ef785765597bde15d5561ef7857555803de15d95600f785765587bde15eaca9ef09332aab7bc24ceacac24f933ab2af93e4ccaaac24f9332aaa7bc24ceacadef0933
noncomputable def c2623tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733028350259) c2623trl c2623trr
noncomputable def c2623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2940653741630) c2623tl c2623tr
noncomputable def c2623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2f7b9ef701ef7848f0949f2bde07bc0078424f7c9f27a00038000), (unpackWindows 7 3 5 0x15654aaab2ac555802a80028000), c2623t⟩
theorem c2623tll_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623tll.values = true := by
  decide +kernel
theorem c2623tlr_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623tlr.values = true := by
  decide +kernel
theorem c2623tl_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22886546081) c2623tll c2623tlr (by decide +kernel) c2623tll_closed c2623tlr_closed
theorem c2623trl_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623trl.values = true := by
  decide +kernel
theorem c2623trr_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623trr.values = true := by
  decide +kernel
theorem c2623tr_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733028350259) c2623trl c2623trr (by decide +kernel) c2623trl_closed c2623trr_closed
theorem c2623t_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2940653741630) c2623tl c2623tr (by decide +kernel) c2623tl_closed c2623tr_closed
noncomputable def c2623 : VerifiedNonhalting4 := ⟨c2623M,
  GhostNGram.check_neverHalts c2623M c2623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2623t_closed)⟩
noncomputable def c2624M : Machine 4 := unpackMachine4 11977453217
noncomputable def c2624tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0d303c40cf1333c4c031000c00330c0cc000f1
noncomputable def c2624tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033c3303ccc0c330ecc0c8300ecc03b330e
noncomputable def c2624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c2624tl c2624tr
noncomputable def c2624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2624t⟩
theorem c2624tl_closed : every (GhostNGram.checkLocal c2624M c2624S 2) c2624tl.values = true := by
  decide +kernel
theorem c2624tr_closed : every (GhostNGram.checkLocal c2624M c2624S 2) c2624tr.values = true := by
  decide +kernel
theorem c2624t_closed : every (GhostNGram.checkLocal c2624M c2624S 2) c2624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c2624tl c2624tr (by decide +kernel) c2624tl_closed c2624tr_closed
noncomputable def c2624 : VerifiedNonhalting4 := ⟨c2624M,
  GhostNGram.check_neverHalts c2624M c2624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2624t_closed)⟩
noncomputable def c2625M : Machine 4 := unpackMachine4 11977493217
noncomputable def c2625tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33332cfcc80c0dcc0cb3c3230cc4cf31000c0c031330c400f1
noncomputable def c2625tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cf33f3c3f033033ccccf0c0383c0ecf3cb33f2cffc83303
noncomputable def c2625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2625tl c2625tr
noncomputable def c2625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2625t⟩
theorem c2625tl_closed : every (GhostNGram.checkLocal c2625M c2625S 2) c2625tl.values = true := by
  decide +kernel
theorem c2625tr_closed : every (GhostNGram.checkLocal c2625M c2625S 2) c2625tr.values = true := by
  decide +kernel
theorem c2625t_closed : every (GhostNGram.checkLocal c2625M c2625S 2) c2625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2625tl c2625tr (by decide +kernel) c2625tl_closed c2625tr_closed
noncomputable def c2625 : VerifiedNonhalting4 := ⟨c2625M,
  GhostNGram.check_neverHalts c2625M c2625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2625t_closed)⟩
noncomputable def c2626M : Machine 4 := unpackMachine4 11977573217
noncomputable def c2626tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33133cc43ff0300c4cc310f3c033f0000c000f00c3c00ff0
noncomputable def c2626tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff4cf3d303f4ccfd030f4cc3d00fc40ff1300f4c33d
noncomputable def c2626tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2626tll c2626tlr
noncomputable def c2626trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff20c03b30f2cf3cb33f2cf0cb333203ff4cffdcc0cb3f32
noncomputable def c2626trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3cc0cf3333cc3cf0ff3833030c3383cce0cf383f03
noncomputable def c2626tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c2626trl c2626trr
noncomputable def c2626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2626tl c2626tr
noncomputable def c2626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2626t⟩
theorem c2626tll_closed : every (GhostNGram.checkLocal c2626M c2626S 2) c2626tll.values = true := by
  decide +kernel
theorem c2626tlr_closed : every (GhostNGram.checkLocal c2626M c2626S 2) c2626tlr.values = true := by
  decide +kernel
theorem c2626tl_closed : every (GhostNGram.checkLocal c2626M c2626S 2) c2626tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2626tll c2626tlr (by decide +kernel) c2626tll_closed c2626tlr_closed
theorem c2626trl_closed : every (GhostNGram.checkLocal c2626M c2626S 2) c2626trl.values = true := by
  decide +kernel
theorem c2626trr_closed : every (GhostNGram.checkLocal c2626M c2626S 2) c2626trr.values = true := by
  decide +kernel
theorem c2626tr_closed : every (GhostNGram.checkLocal c2626M c2626S 2) c2626tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c2626trl c2626trr (by decide +kernel) c2626trl_closed c2626trr_closed
theorem c2626t_closed : every (GhostNGram.checkLocal c2626M c2626S 2) c2626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2626tl c2626tr (by decide +kernel) c2626tl_closed c2626tr_closed
noncomputable def c2626 : VerifiedNonhalting4 := ⟨c2626M,
  GhostNGram.check_neverHalts c2626M c2626S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2626t_closed)⟩
noncomputable def c2627M : Machine 4 := unpackMachine4 12041445217
noncomputable def c2627tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303203cc4cf31003c40331000c0c031330c4c331
noncomputable def c2627tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3cb30f20f3cb3f32cf0c80332cccc830f2
noncomputable def c2627tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c2627tll c2627tlr
noncomputable def c2627trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c3c0e0cc0c300eccfc83ff2cffc80c0e
noncomputable def c2627trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3cc3cf03f3ccccf0030c0cc33033c03cf
noncomputable def c2627tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16131) c2627trl c2627trr
noncomputable def c2627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2627tl c2627tr
noncomputable def c2627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2627t⟩
theorem c2627tll_closed : every (GhostNGram.checkLocal c2627M c2627S 2) c2627tll.values = true := by
  decide +kernel
theorem c2627tlr_closed : every (GhostNGram.checkLocal c2627M c2627S 2) c2627tlr.values = true := by
  decide +kernel
theorem c2627tl_closed : every (GhostNGram.checkLocal c2627M c2627S 2) c2627tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c2627tll c2627tlr (by decide +kernel) c2627tll_closed c2627tlr_closed
theorem c2627trl_closed : every (GhostNGram.checkLocal c2627M c2627S 2) c2627trl.values = true := by
  decide +kernel
theorem c2627trr_closed : every (GhostNGram.checkLocal c2627M c2627S 2) c2627trr.values = true := by
  decide +kernel
theorem c2627tr_closed : every (GhostNGram.checkLocal c2627M c2627S 2) c2627tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16131) c2627trl c2627trr (by decide +kernel) c2627trl_closed c2627trr_closed
theorem c2627t_closed : every (GhostNGram.checkLocal c2627M c2627S 2) c2627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2627tl c2627tr (by decide +kernel) c2627tl_closed c2627tr_closed
noncomputable def c2627 : VerifiedNonhalting4 := ⟨c2627M,
  GhostNGram.check_neverHalts c2627M c2627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2627t_closed)⟩
noncomputable def c2628M : Machine 4 := unpackMachine4 12297445217
noncomputable def c2628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cffccc0cfcccfc0e0cccf3330c8cf1f3c40f100c3031c3c4c0e
noncomputable def c2628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2628t⟩
theorem c2628t_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628t.values = true := by
  decide +kernel
noncomputable def c2628 : VerifiedNonhalting4 := ⟨c2628M,
  GhostNGram.check_neverHalts c2628M c2628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2628t_closed)⟩
noncomputable def c2629M : Machine 4 := unpackMachine4 12553445277
noncomputable def c2629t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cf0c038030e0cccc00f1000c00ccc300c73032
noncomputable def c2629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c2629t⟩
theorem c2629t_closed : every (GhostNGram.checkLocal c2629M c2629S 2) c2629t.values = true := by
  decide +kernel
noncomputable def c2629 : VerifiedNonhalting4 := ⟨c2629M,
  GhostNGram.check_neverHalts c2629M c2629S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2629t_closed)⟩
noncomputable def c2630M : Machine 4 := unpackMachine4 12553445477
noncomputable def c2630t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccccc0cfccc3b300e0cc383333cc0c800f1303c4ccfc000c00cfc300c4300e
noncomputable def c2630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2630t⟩
theorem c2630t_closed : every (GhostNGram.checkLocal c2630M c2630S 2) c2630t.values = true := by
  decide +kernel
noncomputable def c2630 : VerifiedNonhalting4 := ⟨c2630M,
  GhostNGram.check_neverHalts c2630M c2630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2630t_closed)⟩
noncomputable def c2631M : Machine 4 := unpackMachine4 12617493217
noncomputable def c2631tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf1003c4c0f1033c73330000c003300ccc0c031
noncomputable def c2631tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cfccc383333ccccf300e3333730320c038330e
noncomputable def c2631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c2631tl c2631tr
noncomputable def c2631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2631t⟩
theorem c2631tl_closed : every (GhostNGram.checkLocal c2631M c2631S 2) c2631tl.values = true := by
  decide +kernel
theorem c2631tr_closed : every (GhostNGram.checkLocal c2631M c2631S 2) c2631tr.values = true := by
  decide +kernel
theorem c2631t_closed : every (GhostNGram.checkLocal c2631M c2631S 2) c2631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c2631tl c2631tr (by decide +kernel) c2631tl_closed c2631tr_closed
noncomputable def c2631 : VerifiedNonhalting4 := ⟨c2631M,
  GhostNGram.check_neverHalts c2631M c2631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2631t_closed)⟩
noncomputable def c2632M : Machine 4 := unpackMachine4 12617573217
noncomputable def c2632tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f400f103fc4c0fd03fc03ff0000c003f00cfc0c031
noncomputable def c2632tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cf0cf383fce0cccf303230ff40ffd33ff4300e
noncomputable def c2632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c2632tl c2632tr
noncomputable def c2632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2632t⟩
theorem c2632tl_closed : every (GhostNGram.checkLocal c2632M c2632S 2) c2632tl.values = true := by
  decide +kernel
theorem c2632tr_closed : every (GhostNGram.checkLocal c2632M c2632S 2) c2632tr.values = true := by
  decide +kernel
theorem c2632t_closed : every (GhostNGram.checkLocal c2632M c2632S 2) c2632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c2632tl c2632tr (by decide +kernel) c2632tl_closed c2632tr_closed
noncomputable def c2632 : VerifiedNonhalting4 := ⟨c2632M,
  GhostNGram.check_neverHalts c2632M c2632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2632t_closed)⟩
noncomputable def c2633M : Machine 4 := unpackMachine4 12681453217
noncomputable def c2633tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00d00c34c0f100fc703f1300c400f1000c30030003c300f1
noncomputable def c2633tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033cccce0cccf33330c3380ccecc0c8300ecc03b0cce
noncomputable def c2633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c2633tl c2633tr
noncomputable def c2633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c2633t⟩
theorem c2633tl_closed : every (GhostNGram.checkLocal c2633M c2633S 2) c2633tl.values = true := by
  decide +kernel
theorem c2633tr_closed : every (GhostNGram.checkLocal c2633M c2633S 2) c2633tr.values = true := by
  decide +kernel
theorem c2633t_closed : every (GhostNGram.checkLocal c2633M c2633S 2) c2633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c2633tl c2633tr (by decide +kernel) c2633tl_closed c2633tr_closed
noncomputable def c2633 : VerifiedNonhalting4 := ⟨c2633M,
  GhostNGram.check_neverHalts c2633M c2633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2633t_closed)⟩
noncomputable def c2634M : Machine 4 := unpackMachine4 12681493217
noncomputable def c2634tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33332cfccb303200c340f0dcf0c8c33133cc4c031000c00c30330c400f1
noncomputable def c2634tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf0fcccc0cf3333c3c0e0333b3ff2cf3cb33f20c0383333
noncomputable def c2634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2634tl c2634tr
noncomputable def c2634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2634t⟩
theorem c2634tl_closed : every (GhostNGram.checkLocal c2634M c2634S 2) c2634tl.values = true := by
  decide +kernel
theorem c2634tr_closed : every (GhostNGram.checkLocal c2634M c2634S 2) c2634tr.values = true := by
  decide +kernel
theorem c2634t_closed : every (GhostNGram.checkLocal c2634M c2634S 2) c2634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2634tl c2634tr (by decide +kernel) c2634tl_closed c2634tr_closed
noncomputable def c2634 : VerifiedNonhalting4 := ⟨c2634M,
  GhostNGram.check_neverHalts c2634M c2634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2634t_closed)⟩
noncomputable def c2635M : Machine 4 := unpackMachine4 12681573217
noncomputable def c2635tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf4c33d03fc400f100fc4c03d0ffc033f003fc00cf0000c030f00f3c0c031
noncomputable def c2635tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccccc0cf0cf380cce0f3383fce0c038cffdcc0c8c3fd333f403fd03ff430ce
noncomputable def c2635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2635tl c2635tr
noncomputable def c2635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2635t⟩
theorem c2635tl_closed : every (GhostNGram.checkLocal c2635M c2635S 2) c2635tl.values = true := by
  decide +kernel
theorem c2635tr_closed : every (GhostNGram.checkLocal c2635M c2635S 2) c2635tr.values = true := by
  decide +kernel
theorem c2635t_closed : every (GhostNGram.checkLocal c2635M c2635S 2) c2635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2635tl c2635tr (by decide +kernel) c2635tl_closed c2635tr_closed
noncomputable def c2635 : VerifiedNonhalting4 := ⟨c2635M,
  GhostNGram.check_neverHalts c2635M c2635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2635t_closed)⟩
noncomputable def c2636M : Machine 4 := unpackMachine4 14601445277
noncomputable def c2636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff30e303830e330f0f1c0cb03100c0c0c03c4c32
noncomputable def c2636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2636t⟩
theorem c2636t_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636t.values = true := by
  decide +kernel
noncomputable def c2636 : VerifiedNonhalting4 := ⟨c2636M,
  GhostNGram.check_neverHalts c2636M c2636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2636t_closed)⟩
noncomputable def c2637M : Machine 4 := unpackMachine4 15305445277
noncomputable def c2637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffccf3c038c0e03ff03203c70f100c40303030cccc0c4c32
noncomputable def c2637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2637t⟩
theorem c2637t_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637t.values = true := by
  decide +kernel
noncomputable def c2637 : VerifiedNonhalting4 := ⟨c2637M,
  GhostNGram.check_neverHalts c2637M c2637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2637t_closed)⟩
noncomputable def c2638M : Machine 4 := unpackMachine4 14601445297
noncomputable def c2638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc0ec00c0ff03c70f100c0c0cc0c4c32
noncomputable def c2638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2638t⟩
theorem c2638t_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638t.values = true := by
  decide +kernel
noncomputable def c2638 : VerifiedNonhalting4 := ⟨c2638M,
  GhostNGram.check_neverHalts c2638M c2638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2638t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c2639M : Machine 4 := unpackMachine4 14089493397
noncomputable def c2639tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c4c031003c4c0f10ccc33330000c3303000cc3300c
noncomputable def c2639tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303fc330eccc38c03fcc0c8300e303340ccd33337300e
noncomputable def c2639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2639tl c2639tr
noncomputable def c2639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2639t⟩
theorem c2639tl_closed : every (GhostNGram.checkLocal c2639M c2639S 2) c2639tl.values = true := by
  decide +kernel
theorem c2639tr_closed : every (GhostNGram.checkLocal c2639M c2639S 2) c2639tr.values = true := by
  decide +kernel
theorem c2639t_closed : every (GhostNGram.checkLocal c2639M c2639S 2) c2639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2639tl c2639tr (by decide +kernel) c2639tl_closed c2639tr_closed
noncomputable def c2639 : VerifiedNonhalting4 := ⟨c2639M,
  GhostNGram.check_neverHalts c2639M c2639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2639t_closed)⟩
noncomputable def c2640M : Machine 4 := unpackMachine4 14089573397
noncomputable def c2640tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff1cc030c031003c40ff0000c330300cfc03ff0
noncomputable def c2640tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff0cf383fce300ff303230ff40ffd33ff4300e
noncomputable def c2640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2640tl c2640tr
noncomputable def c2640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2640t⟩
theorem c2640tl_closed : every (GhostNGram.checkLocal c2640M c2640S 2) c2640tl.values = true := by
  decide +kernel
theorem c2640tr_closed : every (GhostNGram.checkLocal c2640M c2640S 2) c2640tr.values = true := by
  decide +kernel
theorem c2640t_closed : every (GhostNGram.checkLocal c2640M c2640S 2) c2640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2640tl c2640tr (by decide +kernel) c2640tl_closed c2640tr_closed
noncomputable def c2640 : VerifiedNonhalting4 := ⟨c2640M,
  GhostNGram.check_neverHalts c2640M c2640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2640t_closed)⟩
noncomputable def c2641M : Machine 4 := unpackMachine4 14089509437
noncomputable def c2641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc30e30c8c0ecc380f1c3c4c3c00c3c30c0c4ccd
noncomputable def c2641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2641t⟩
theorem c2641t_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641t.values = true := by
  decide +kernel
noncomputable def c2641 : VerifiedNonhalting4 := ⟨c2641M,
  GhostNGram.check_neverHalts c2641M c2641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2641t_closed)⟩
noncomputable def c2642M : Machine 4 := unpackMachine4 14089597437
noncomputable def c2642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1f3f303103c7c3c00c3c3030f0cfc
noncomputable def c2642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffc0fff3f4c32303b0ff
noncomputable def c2642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2642tl c2642tr
noncomputable def c2642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2642t⟩
theorem c2642tl_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642tl.values = true := by
  decide +kernel
theorem c2642tr_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642tr.values = true := by
  decide +kernel
theorem c2642t_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2642tl c2642tr (by decide +kernel) c2642tl_closed c2642tr_closed
noncomputable def c2642 : VerifiedNonhalting4 := ⟨c2642M,
  GhostNGram.check_neverHalts c2642M c2642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2642t_closed)⟩
noncomputable def c2643M : Machine 4 := unpackMachine4 14089469537
noncomputable def c2643tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03f0c0fccc0f3f3f00c0f000fcccfc3c3f00cfc303f0000c003f030fc0f3f0
noncomputable def c2643tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff1003373ff1f3fc43ff13ffc40ff1c3fc400f1000c4c031c03c4cff1
noncomputable def c2643tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246012) c2643tll c2643tlr
noncomputable def c2643trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330320003bffcdcff34ffcd0c0c8cfcdf3f340fcd30337c0cdc3f343fcd
noncomputable def c2643trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fff03fc00ff3cf3bf3cec03ffc3ce0cf3b03ce0c03803ce30f3b33ce
noncomputable def c2643tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c2643trl c2643trr
noncomputable def c2643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c2643tl c2643tr
noncomputable def c2643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2643t⟩
theorem c2643tll_closed : every (GhostNGram.checkLocal c2643M c2643S 2) c2643tll.values = true := by
  decide +kernel
theorem c2643tlr_closed : every (GhostNGram.checkLocal c2643M c2643S 2) c2643tlr.values = true := by
  decide +kernel
theorem c2643tl_closed : every (GhostNGram.checkLocal c2643M c2643S 2) c2643tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246012) c2643tll c2643tlr (by decide +kernel) c2643tll_closed c2643tlr_closed
theorem c2643trl_closed : every (GhostNGram.checkLocal c2643M c2643S 2) c2643trl.values = true := by
  decide +kernel
theorem c2643trr_closed : every (GhostNGram.checkLocal c2643M c2643S 2) c2643trr.values = true := by
  decide +kernel
theorem c2643tr_closed : every (GhostNGram.checkLocal c2643M c2643S 2) c2643tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c2643trl c2643trr (by decide +kernel) c2643trl_closed c2643trr_closed
theorem c2643t_closed : every (GhostNGram.checkLocal c2643M c2643S 2) c2643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c2643tl c2643tr (by decide +kernel) c2643tl_closed c2643tr_closed
noncomputable def c2643 : VerifiedNonhalting4 := ⟨c2643M,
  GhostNGram.check_neverHalts c2643M c2643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2643t_closed)⟩
noncomputable def c2644M : Machine 4 := unpackMachine4 14089477537
noncomputable def c2644tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc033f0ccfc0f3f0c0fc0c3f0000c0303000fc3c3f0
noncomputable def c2644tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3fff00c0f3303c0ffc33ff0c3fc0cff0f3fc0fff0
noncomputable def c2644tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4080) c2644tlll c2644tllr
noncomputable def c2644tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccff0c3fcf0ff033fccc3f003fc303f3c0fc0c3f303fc
noncomputable def c2644tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc400f1c03c40ff10fff33ffcc3ff0cffcf3ff0c031
noncomputable def c2644tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c2644tlrl c2644tlrr
noncomputable def c2644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196860) c2644tll c2644tlr
noncomputable def c2644trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f3700cd30337c0cd3ffc7fff1f3fc43ff1cffc400cd
noncomputable def c2644trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc038ffcdfff373032f3f343fcd03f370fcd33f373fcd
noncomputable def c2644trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c2644trll c2644trlr
noncomputable def c2644trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03ffffce000ff003f0ff3b3fceccf38f3cefcf38ffce
noncomputable def c2644trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfff03fff0fff33ffcc3fff03fc03ffc0fffc3ff
noncomputable def c2644trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49407) c2644trrl c2644trrr
noncomputable def c2644tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c2644trl c2644trr
noncomputable def c2644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c2644tl c2644tr
noncomputable def c2644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2644t⟩
theorem c2644tlll_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tlll.values = true := by
  decide +kernel
theorem c2644tllr_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tllr.values = true := by
  decide +kernel
theorem c2644tll_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4080) c2644tlll c2644tllr (by decide +kernel) c2644tlll_closed c2644tllr_closed
theorem c2644tlrl_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tlrl.values = true := by
  decide +kernel
theorem c2644tlrr_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tlrr.values = true := by
  decide +kernel
theorem c2644tlr_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c2644tlrl c2644tlrr (by decide +kernel) c2644tlrl_closed c2644tlrr_closed
theorem c2644tl_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196860) c2644tll c2644tlr (by decide +kernel) c2644tll_closed c2644tlr_closed
theorem c2644trll_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644trll.values = true := by
  decide +kernel
theorem c2644trlr_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644trlr.values = true := by
  decide +kernel
theorem c2644trl_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c2644trll c2644trlr (by decide +kernel) c2644trll_closed c2644trlr_closed
theorem c2644trrl_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644trrl.values = true := by
  decide +kernel
theorem c2644trrr_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644trrr.values = true := by
  decide +kernel
theorem c2644trr_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49407) c2644trrl c2644trrr (by decide +kernel) c2644trrl_closed c2644trrr_closed
theorem c2644tr_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c2644trl c2644trr (by decide +kernel) c2644trl_closed c2644trr_closed
theorem c2644t_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c2644tl c2644tr (by decide +kernel) c2644tl_closed c2644tr_closed
noncomputable def c2644 : VerifiedNonhalting4 := ⟨c2644M,
  GhostNGram.check_neverHalts c2644M c2644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2644t_closed)⟩
noncomputable def c2645M : Machine 4 := unpackMachine4 14089557537
noncomputable def c2645tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f030fccffc3303c3c0f333f003fc3f030000c0f0300cfc03ff0
noncomputable def c2645tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ffc3fff00ffc33ff03ffc0cff333fc3c3f003fc30ff0f3fc
noncomputable def c2645tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209148) c2645tll c2645tlr
noncomputable def c2645trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffdcc0cbf0fd30ff40ffd0c3f730fd003c40ff1303f4f0fd
noncomputable def c2645trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fffcffff30ff0cfff33ff3c0fff03f0cf383fcecc0fcc0ff
noncomputable def c2645tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2645trl c2645trr
noncomputable def c2645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c2645tl c2645tr
noncomputable def c2645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2645t⟩
theorem c2645tll_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645tll.values = true := by
  decide +kernel
theorem c2645tlr_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645tlr.values = true := by
  decide +kernel
theorem c2645tl_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209148) c2645tll c2645tlr (by decide +kernel) c2645tll_closed c2645tlr_closed
theorem c2645trl_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645trl.values = true := by
  decide +kernel
theorem c2645trr_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645trr.values = true := by
  decide +kernel
theorem c2645tr_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2645trl c2645trr (by decide +kernel) c2645trl_closed c2645trr_closed
theorem c2645t_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c2645tl c2645tr (by decide +kernel) c2645tl_closed c2645tr_closed
noncomputable def c2645 : VerifiedNonhalting4 := ⟨c2645M,
  GhostNGram.check_neverHalts c2645M c2645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2645t_closed)⟩
noncomputable def c2646M : Machine 4 := unpackMachine4 14089493577
noncomputable def c2646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff0ce03ffc0e30c8c0e033bcf1c3c4cf1c0c4030c0c0c3c03c400d
noncomputable def c2646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2646t⟩
theorem c2646t_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646t.values = true := by
  decide +kernel
noncomputable def c2646 : VerifiedNonhalting4 := ⟨c2646M,
  GhostNGram.check_neverHalts c2646M c2646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2646t_closed)⟩
noncomputable def c2647M : Machine 4 := unpackMachine4 18313445377
noncomputable def c2647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0fff00f00e3038c3f30c80f1c3c403100c0c0cc0c400e
noncomputable def c2647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2647t⟩
theorem c2647t_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647t.values = true := by
  decide +kernel
noncomputable def c2647 : VerifiedNonhalting4 := ⟨c2647M,
  GhostNGram.check_neverHalts c2647M c2647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2647t_closed)⟩
noncomputable def c2648M : Machine 4 := unpackMachine4 18313445397
noncomputable def c2648tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c8c031003c4300c000c0000c30033300c
noncomputable def c2648tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fcc03fcc0fcf0030000c3003cc00c003f
noncomputable def c2648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2648tl c2648tr
noncomputable def c2648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c2648t⟩
theorem c2648tl_closed : every (GhostNGram.checkLocal c2648M c2648S 2) c2648tl.values = true := by
  decide +kernel
theorem c2648tr_closed : every (GhostNGram.checkLocal c2648M c2648S 2) c2648tr.values = true := by
  decide +kernel
theorem c2648t_closed : every (GhostNGram.checkLocal c2648M c2648S 2) c2648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2648tl c2648tr (by decide +kernel) c2648tl_closed c2648tr_closed
noncomputable def c2648 : VerifiedNonhalting4 := ⟨c2648M,
  GhostNGram.check_neverHalts c2648M c2648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2648t_closed)⟩
noncomputable def c2649M : Machine 4 := unpackMachine4 18313445597
noncomputable def c2649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcc0ef00cc3f03c70f100c0c3cc0c4c32
noncomputable def c2649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2649t⟩
theorem c2649t_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649t.values = true := by
  decide +kernel
noncomputable def c2649 : VerifiedNonhalting4 := ⟨c2649M,
  GhostNGram.check_neverHalts c2649M c2649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2649t_closed)⟩
noncomputable def c2650M : Machine 4 := unpackMachine4 18633501217
noncomputable def c2650tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7dea01ea3c1f7aea318e87dea3d463a1f7ac7518e87dea01c63a1f7a8e318e800000000601f7480001807dea000e3a1f7ac6318e8
noncomputable def c2650tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x53ee000f4940006b9c61503ee000f494afb8003d250000000ca04000738c2817deb18ea3c1f7aea3a8f001540000a040006b9c281
noncomputable def c2650tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2163202042096) c2650tlll c2650tllr
noncomputable def c2650tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ee38c75540fb8071d552bee01c75554fb8071d5500011d738f4002c75ce3d00003d738f40028f5ce3d01543d738f4055475ce3d
noncomputable def c2650tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x53ee3d475554fbea31d5503ee3d47554afb8f51d5553ef18c75540fbea31d5553ee38c75540fbc631d552bef18c7554afbea31d55
noncomputable def c2650tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 754721168725) c2650tlrl c2650tlrr
noncomputable def c2650tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 783928489) c2650tll c2650tlr
noncomputable def c2650trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15f18eb9740578e3ae5d2a9e38eb974007c63ae5d015e01eb974aa7807ae5d2bef1d475554fbc751d55001e01eb9740078e3ae5d
noncomputable def c2650trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1731d727c80028f5c9f201723d727c8002c75c9f22a8a0000e08002800050e001fa8eb974057ea3ae5d2a9fa8eb974002eb9c9b2
noncomputable def c2650trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732231347805) c2650trll c2650trlr
noncomputable def c2650trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbae4df9c007c75cbcf015f1d72f3c007eb9cbcf2a9e0002e7c0078f5cbcf0154001de5c0006b937970001ce4de5c0578f5cbcf
noncomputable def c2650trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xfbc75caf303efa8eabccafbea3aaf303ee3d72bcc0fbc63aaf32bee01eabcc0fb8e3aaf32bee38eabccafbc63aaf3
noncomputable def c2650trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67512019699) c2650trrl c2650trrr
noncomputable def c2650tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1441901053059) c2650trl c2650trr
noncomputable def c2650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67586301269) c2650tl c2650tr
noncomputable def c2650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1ae723ae0f5cd47518e871d007a8ea23d47518c6311c6201c40018000), (unpackWindows 9 3 5 0x29f72bee07dcaa780af001e02a80028000), c2650t⟩
theorem c2650tlll_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650tlll.values = true := by
  decide +kernel
theorem c2650tllr_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650tllr.values = true := by
  decide +kernel
theorem c2650tll_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2163202042096) c2650tlll c2650tllr (by decide +kernel) c2650tlll_closed c2650tllr_closed
theorem c2650tlrl_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650tlrl.values = true := by
  decide +kernel
theorem c2650tlrr_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650tlrr.values = true := by
  decide +kernel
theorem c2650tlr_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 754721168725) c2650tlrl c2650tlrr (by decide +kernel) c2650tlrl_closed c2650tlrr_closed
theorem c2650tl_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 783928489) c2650tll c2650tlr (by decide +kernel) c2650tll_closed c2650tlr_closed
theorem c2650trll_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650trll.values = true := by
  decide +kernel
theorem c2650trlr_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650trlr.values = true := by
  decide +kernel
theorem c2650trl_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732231347805) c2650trll c2650trlr (by decide +kernel) c2650trll_closed c2650trlr_closed
theorem c2650trrl_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650trrl.values = true := by
  decide +kernel
theorem c2650trrr_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650trrr.values = true := by
  decide +kernel
theorem c2650trr_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67512019699) c2650trrl c2650trrr (by decide +kernel) c2650trrl_closed c2650trrr_closed
theorem c2650tr_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1441901053059) c2650trl c2650trr (by decide +kernel) c2650trl_closed c2650trr_closed
theorem c2650t_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67586301269) c2650tl c2650tr (by decide +kernel) c2650tl_closed c2650tr_closed
noncomputable def c2650 : VerifiedNonhalting4 := ⟨c2650M,
  GhostNGram.check_neverHalts c2650M c2650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2650t_closed)⟩
noncomputable def c2651M : Machine 4 := unpackMachine4 18633509217
noncomputable def c2651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ccdf3340f100c3c30c0c70f1
noncomputable def c2651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fff0e0c3b30e3c3bc33
noncomputable def c2651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2651tl c2651tr
noncomputable def c2651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2651t⟩
theorem c2651tl_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651tl.values = true := by
  decide +kernel
theorem c2651tr_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651tr.values = true := by
  decide +kernel
theorem c2651t_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2651tl c2651tr (by decide +kernel) c2651tl_closed c2651tr_closed
noncomputable def c2651 : VerifiedNonhalting4 := ⟨c2651M,
  GhostNGram.check_neverHalts c2651M c2651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2651t_closed)⟩
noncomputable def c2652M : Machine 4 := unpackMachine4 18633581217
noncomputable def c2652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdc3f4cfdffc73f13fc703df3c70f133c703100c3c3003c43f1
noncomputable def c2652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0fff0ccfceff38c3f3338c0ef03bffdcff4ffd30cbcce
noncomputable def c2652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2652tl c2652tr
noncomputable def c2652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2652t⟩
theorem c2652tl_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652tl.values = true := by
  decide +kernel
theorem c2652tr_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652tr.values = true := by
  decide +kernel
theorem c2652t_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2652tl c2652tr (by decide +kernel) c2652tl_closed c2652tr_closed
noncomputable def c2652 : VerifiedNonhalting4 := ⟨c2652M,
  GhostNGram.check_neverHalts c2652M c2652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2652t_closed)⟩
noncomputable def c2653M : Machine 4 := unpackMachine4 18633589217
noncomputable def c2653tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f7c0fd3c3f400f1000c3f030300c4c0fd
noncomputable def c2653tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf3833ceccf3bf3f20cfcb33f23cfc8300e
noncomputable def c2653tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2653tll c2653tlr
noncomputable def c2653trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcf0fffc3fff03f3c0cff033cc0fcc0ff
noncomputable def c2653trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffff3fff3fffccfff3cffff3ff03ffc3fff
noncomputable def c2653tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209919) c2653trl c2653trr
noncomputable def c2653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c2653tl c2653tr
noncomputable def c2653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2653t⟩
theorem c2653tll_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653tll.values = true := by
  decide +kernel
theorem c2653tlr_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653tlr.values = true := by
  decide +kernel
theorem c2653tl_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2653tll c2653tlr (by decide +kernel) c2653tll_closed c2653tlr_closed
theorem c2653trl_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653trl.values = true := by
  decide +kernel
theorem c2653trr_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653trr.values = true := by
  decide +kernel
theorem c2653tr_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209919) c2653trl c2653trr (by decide +kernel) c2653trl_closed c2653trr_closed
theorem c2653t_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c2653tl c2653tr (by decide +kernel) c2653tl_closed c2653tr_closed
noncomputable def c2653 : VerifiedNonhalting4 := ⟨c2653M,
  GhostNGram.check_neverHalts c2653M c2653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2653t_closed)⟩
noncomputable def c2654M : Machine 4 := unpackMachine4 18633597217
noncomputable def c2654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcfd30c8c0e03c70f100c3c30c0c4cfd
noncomputable def c2654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c2654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c2654tl c2654tr
noncomputable def c2654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2654t⟩
theorem c2654tl_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654tl.values = true := by
  decide +kernel
theorem c2654tr_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654tr.values = true := by
  decide +kernel
theorem c2654t_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c2654tl c2654tr (by decide +kernel) c2654tl_closed c2654tr_closed
noncomputable def c2654 : VerifiedNonhalting4 := ⟨c2654M,
  GhostNGram.check_neverHalts c2654M c2654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2654t_closed)⟩
noncomputable def c2655M : Machine 4 := unpackMachine4 18953445377
noncomputable def c2655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ffc330c3b30e30ff0f130cb03100c0ccc03c4c0e
noncomputable def c2655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2655t⟩
theorem c2655t_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655t.values = true := by
  decide +kernel
noncomputable def c2655 : VerifiedNonhalting4 := ⟨c2655M,
  GhostNGram.check_neverHalts c2655M c2655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2655t_closed)⟩
noncomputable def c2656M : Machine 4 := unpackMachine4 18953445597
noncomputable def c2656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c3c4c32303b03100c0cfcf3f00f1
noncomputable def c2656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c2656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c2656tl c2656tr
noncomputable def c2656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2656t⟩
theorem c2656tl_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656tl.values = true := by
  decide +kernel
theorem c2656tr_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656tr.values = true := by
  decide +kernel
theorem c2656t_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c2656tl c2656tr (by decide +kernel) c2656tl_closed c2656tr_closed
noncomputable def c2656 : VerifiedNonhalting4 := ⟨c2656M,
  GhostNGram.check_neverHalts c2656M c2656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2656t_closed)⟩
noncomputable def c2657M : Machine 4 := unpackMachine4 19081493217
noncomputable def c2657tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00d003340cf1003c4c0f1333c43330cccc33030000c0303000cc0c031
noncomputable def c2657tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0fcc0ff0c33b30ce3c0cf300e0cc3b303203334cccd0c03b330e
noncomputable def c2657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2657tl c2657tr
noncomputable def c2657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2657t⟩
theorem c2657tl_closed : every (GhostNGram.checkLocal c2657M c2657S 2) c2657tl.values = true := by
  decide +kernel
theorem c2657tr_closed : every (GhostNGram.checkLocal c2657M c2657S 2) c2657tr.values = true := by
  decide +kernel
theorem c2657t_closed : every (GhostNGram.checkLocal c2657M c2657S 2) c2657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2657tl c2657tr (by decide +kernel) c2657tl_closed c2657tr_closed
noncomputable def c2657 : VerifiedNonhalting4 := ⟨c2657M,
  GhostNGram.check_neverHalts c2657M c2657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2657t_closed)⟩
noncomputable def c2658M : Machine 4 := unpackMachine4 19081573217
noncomputable def c2658tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03d303f400f1cffc0c03103fc733f003fc330f0000c030f00cfc03ff0
noncomputable def c2658tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0fcc0ff0cf383fce3c0cc300e0c338cffd30ff40ffdcc0cb30ce
noncomputable def c2658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2658tl c2658tr
noncomputable def c2658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2658t⟩
theorem c2658tl_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658tl.values = true := by
  decide +kernel
theorem c2658tr_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658tr.values = true := by
  decide +kernel
theorem c2658t_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2658tl c2658tr (by decide +kernel) c2658tl_closed c2658tr_closed
noncomputable def c2658 : VerifiedNonhalting4 := ⟨c2658M,
  GhostNGram.check_neverHalts c2658M c2658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2658t_closed)⟩
noncomputable def c2659M : Machine 4 := unpackMachine4 20489453277
noncomputable def c2659t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xce303fc0fcdcc0c8300e300c400f1000c033f000f30000d
noncomputable def c2659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2659t⟩
theorem c2659t_closed : every (GhostNGram.checkLocal c2659M c2659S 2) c2659t.values = true := by
  decide +kernel
noncomputable def c2659 : VerifiedNonhalting4 := ⟨c2659M,
  GhostNGram.check_neverHalts c2659M c2659S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2659t_closed)⟩
noncomputable def c2660M : Machine 4 := unpackMachine4 20489453497
noncomputable def c2660t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ff30320c038c0ff300c400f1000c033f000ff00fcd
noncomputable def c2660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2660t⟩
theorem c2660t_closed : every (GhostNGram.checkLocal c2660M c2660S 2) c2660t.values = true := by
  decide +kernel
noncomputable def c2660 : VerifiedNonhalting4 := ⟨c2660M,
  GhostNGram.check_neverHalts c2660M c2660S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2660t_closed)⟩
noncomputable def c2661M : Machine 4 := unpackMachine4 20489461217
noncomputable def c2661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc400dcfc70f10fc4ff1c0c7ff000c73f000c03f03fc00f1
noncomputable def c2661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3f38ccef33bfce30c8fcdff343cd03370cdcf34c0e
noncomputable def c2661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2661tl c2661tr
noncomputable def c2661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2661t⟩
theorem c2661tl_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661tl.values = true := by
  decide +kernel
theorem c2661tr_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661tr.values = true := by
  decide +kernel
theorem c2661t_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2661tl c2661tr (by decide +kernel) c2661tl_closed c2661tr_closed
noncomputable def c2661 : VerifiedNonhalting4 := ⟨c2661M,
  GhostNGram.check_neverHalts c2661M c2661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2661t_closed)⟩
noncomputable def c2662M : Machine 4 := unpackMachine4 20489469217
noncomputable def c2662tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c400f13cfc3f3f0000c7c3f00cfc303f0000c003f030fc333f0
noncomputable def c2662tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30337c0cdfffc400cdc03343ff1cffc4cff103fc70ff1f3fc4fff1
noncomputable def c2662tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2662tll c2662tlr
noncomputable def c2662trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0038300e0c0cb30320003b3fcd3ff37cfcdc3f34cfcd0ff37ffcd
noncomputable def c2662trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fff03fff3ce003ff00ff0cf3b33cec0f38c3cef0f38f3ce
noncomputable def c2662tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c2662trl c2662trr
noncomputable def c2662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2662tl c2662tr
noncomputable def c2662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2662t⟩
theorem c2662tll_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662tll.values = true := by
  decide +kernel
theorem c2662tlr_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662tlr.values = true := by
  decide +kernel
theorem c2662tl_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2662tll c2662tlr (by decide +kernel) c2662tll_closed c2662tlr_closed
theorem c2662trl_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662trl.values = true := by
  decide +kernel
theorem c2662trr_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662trr.values = true := by
  decide +kernel
theorem c2662tr_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c2662trl c2662trr (by decide +kernel) c2662trl_closed c2662trr_closed
theorem c2662t_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2662tl c2662tr (by decide +kernel) c2662tl_closed c2662tr_closed
noncomputable def c2662 : VerifiedNonhalting4 := ⟨c2662M,
  GhostNGram.check_neverHalts c2662M c2662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2662t_closed)⟩
noncomputable def c2663M : Machine 4 := unpackMachine4 20553477217
noncomputable def c2663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc337ff1c0373f1c3c43f13fc70313fc3ff00fc003003c30f0cfc00f1
noncomputable def c2663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff00fffce000c0fff338c0e333bfcdcf34fcd30c8fce
noncomputable def c2663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2663tl c2663tr
noncomputable def c2663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2663t⟩
theorem c2663tl_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663tl.values = true := by
  decide +kernel
theorem c2663tr_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663tr.values = true := by
  decide +kernel
theorem c2663t_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2663tl c2663tr (by decide +kernel) c2663tl_closed c2663tr_closed
noncomputable def c2663 : VerifiedNonhalting4 := ⟨c2663M,
  GhostNGram.check_neverHalts c2663M c2663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2663t_closed)⟩
noncomputable def c2664M : Machine 4 := unpackMachine4 20617477217
noncomputable def c2664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc034ff1ffc43f103c70f1cfc40313fc3ff00fc003003c30f0cfc3031
noncomputable def c2664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffc03fff3800303ffcce3038cceff343cdcf34fcd30c8fce
noncomputable def c2664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2664tl c2664tr
noncomputable def c2664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2664t⟩
theorem c2664tl_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664tl.values = true := by
  decide +kernel
theorem c2664tr_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664tr.values = true := by
  decide +kernel
theorem c2664t_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2664tl c2664tr (by decide +kernel) c2664tl_closed c2664tr_closed
noncomputable def c2664 : VerifiedNonhalting4 := ⟨c2664M,
  GhostNGram.check_neverHalts c2664M c2664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2664t_closed)⟩
noncomputable def c2665M : Machine 4 := unpackMachine4 20681477217
noncomputable def c2665tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30313fc3ff000c43f000c00f0c3c33f0
noncomputable def c2665tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3700dc334ff1c3c43f1cfc7ff1
noncomputable def c2665tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2665tll c2665tlr
noncomputable def c2665trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce3038ccef338c323f37fcd00c800e
noncomputable def c2665trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc03f000c0c3c30c0ff
noncomputable def c2665tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c2665trl c2665trr
noncomputable def c2665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2665tl c2665tr
noncomputable def c2665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2665t⟩
theorem c2665tll_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665tll.values = true := by
  decide +kernel
theorem c2665tlr_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665tlr.values = true := by
  decide +kernel
theorem c2665tl_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2665tll c2665tlr (by decide +kernel) c2665tll_closed c2665tlr_closed
theorem c2665trl_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665trl.values = true := by
  decide +kernel
theorem c2665trr_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665trr.values = true := by
  decide +kernel
theorem c2665tr_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c2665trl c2665trr (by decide +kernel) c2665trl_closed c2665trr_closed
theorem c2665t_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2665tl c2665tr (by decide +kernel) c2665tl_closed c2665tr_closed
noncomputable def c2665 : VerifiedNonhalting4 := ⟨c2665M,
  GhostNGram.check_neverHalts c2665M c2665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2665t_closed)⟩
noncomputable def c2666M : Machine 4 := unpackMachine4 20745477217
noncomputable def c2666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc337ff1c0373f1c3c43f13fc70313fc3ff00fc003003c30f0cfc00f1
noncomputable def c2666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff00fffce000c0fff338c0e333bfcdcf34fcd30c8fce
noncomputable def c2666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2666tl c2666tr
noncomputable def c2666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2666t⟩
theorem c2666tl_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666tl.values = true := by
  decide +kernel
theorem c2666tr_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666tr.values = true := by
  decide +kernel
theorem c2666t_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2666tl c2666tr (by decide +kernel) c2666tl_closed c2666tr_closed
noncomputable def c2666 : VerifiedNonhalting4 := ⟨c2666M,
  GhostNGram.check_neverHalts c2666M c2666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2666t_closed)⟩
noncomputable def c2667M : Machine 4 := unpackMachine4 20873477217
noncomputable def c2667tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3031cfc0ff0ffc30f000c303003c03f0
noncomputable def c2667tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc034ff1ffc43f1c3c4cf1f3c73f1
noncomputable def c2667tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2667tll c2667tlr
noncomputable def c2667trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3338c0ef03bfcd0f373cd3f34c32
noncomputable def c2667trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc03f3f3bfce000c0ff
noncomputable def c2667tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2667trl c2667trr
noncomputable def c2667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2667tl c2667tr
noncomputable def c2667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2667t⟩
theorem c2667tll_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tll.values = true := by
  decide +kernel
theorem c2667tlr_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tlr.values = true := by
  decide +kernel
theorem c2667tl_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2667tll c2667tlr (by decide +kernel) c2667tll_closed c2667tlr_closed
theorem c2667trl_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667trl.values = true := by
  decide +kernel
theorem c2667trr_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667trr.values = true := by
  decide +kernel
theorem c2667tr_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2667trl c2667trr (by decide +kernel) c2667trl_closed c2667trr_closed
theorem c2667t_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2667tl c2667tr (by decide +kernel) c2667tl_closed c2667tr_closed
noncomputable def c2667 : VerifiedNonhalting4 := ⟨c2667M,
  GhostNGram.check_neverHalts c2667M c2667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2667t_closed)⟩
noncomputable def c2668M : Machine 4 := unpackMachine4 20937477217
noncomputable def c2668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc034ff1ffc43f103c70f1cfc40313fc3ff00fc003003c30f0cfc3031
noncomputable def c2668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffc03fff3800303ffcce3038cceff343cdcf34fcd30c8fce
noncomputable def c2668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2668tl c2668tr
noncomputable def c2668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2668t⟩
theorem c2668tl_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668tl.values = true := by
  decide +kernel
theorem c2668tr_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668tr.values = true := by
  decide +kernel
theorem c2668t_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2668tl c2668tr (by decide +kernel) c2668tl_closed c2668tr_closed
noncomputable def c2668 : VerifiedNonhalting4 := ⟨c2668M,
  GhostNGram.check_neverHalts c2668M c2668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2668t_closed)⟩
noncomputable def c2669M : Machine 4 := unpackMachine4 21001477217
noncomputable def c2669tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc333f03cfc3f3f030fc3c3f0000c0c0f0f03c033f0
noncomputable def c2669tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c4c031003c700f1cffc0fff033fc3cff00ffc3fff0
noncomputable def c2669tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200688) c2669tlll c2669tllr
noncomputable def c2669tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc4cff1f3fc43ff1fcfc40ff10cfc733f13cfc70ff1
noncomputable def c2669tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f340fcdc3f34cfcdf0334c3cdfffc7c00d30337c3cd
noncomputable def c2669tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2669tlrl c2669tlrr
noncomputable def c2669tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c2669tll c2669tlr
noncomputable def c2669trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c38300ecc038030e300cbc032cff34ffcdfff373032
noncomputable def c2669trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf3bf0ce0cf3b33ce3cc3bf30ef0c38330eccc38f0ce
noncomputable def c2669trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c2669trll c2669trlr
noncomputable def c2669trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00ff30c33c30ff0c3fff3b00030ff3b3fce3ff3830c3
noncomputable def c2669trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3ffc0fffc3ffccfffc0ffcc3ff303ffc0ff00fffc3ff
noncomputable def c2669trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196863) c2669trrl c2669trrr
noncomputable def c2669tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c2669trl c2669trr
noncomputable def c2669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c2669tl c2669tr
noncomputable def c2669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2669t⟩
theorem c2669tlll_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669tlll.values = true := by
  decide +kernel
theorem c2669tllr_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669tllr.values = true := by
  decide +kernel
theorem c2669tll_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200688) c2669tlll c2669tllr (by decide +kernel) c2669tlll_closed c2669tllr_closed
theorem c2669tlrl_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669tlrl.values = true := by
  decide +kernel
theorem c2669tlrr_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669tlrr.values = true := by
  decide +kernel
theorem c2669tlr_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2669tlrl c2669tlrr (by decide +kernel) c2669tlrl_closed c2669tlrr_closed
theorem c2669tl_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c2669tll c2669tlr (by decide +kernel) c2669tll_closed c2669tlr_closed
theorem c2669trll_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669trll.values = true := by
  decide +kernel
theorem c2669trlr_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669trlr.values = true := by
  decide +kernel
theorem c2669trl_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c2669trll c2669trlr (by decide +kernel) c2669trll_closed c2669trlr_closed
theorem c2669trrl_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669trrl.values = true := by
  decide +kernel
theorem c2669trrr_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669trrr.values = true := by
  decide +kernel
theorem c2669trr_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196863) c2669trrl c2669trrr (by decide +kernel) c2669trrl_closed c2669trrr_closed
theorem c2669tr_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c2669trl c2669trr (by decide +kernel) c2669trl_closed c2669trr_closed
theorem c2669t_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c2669tl c2669tr (by decide +kernel) c2669tl_closed c2669tr_closed
noncomputable def c2669 : VerifiedNonhalting4 := ⟨c2669M,
  GhostNGram.check_neverHalts c2669M c2669S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2669t_closed)⟩
noncomputable def c2670M : Machine 4 := unpackMachine4 21193477217
noncomputable def c2670tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc30f000c0c3003c03f0
noncomputable def c2670tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x337ff1c0373f103c70f10fc4ff1
noncomputable def c2670tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c2670tll c2670tlr
noncomputable def c2670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffc03fff3803303ffcce3038cceff343cdcf34fcd30c8fce
noncomputable def c2670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2670tl c2670tr
noncomputable def c2670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2670t⟩
theorem c2670tll_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670tll.values = true := by
  decide +kernel
theorem c2670tlr_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670tlr.values = true := by
  decide +kernel
theorem c2670tl_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c2670tll c2670tlr (by decide +kernel) c2670tll_closed c2670tlr_closed
theorem c2670tr_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670tr.values = true := by
  decide +kernel
theorem c2670t_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2670tl c2670tr (by decide +kernel) c2670tl_closed c2670tr_closed
noncomputable def c2670 : VerifiedNonhalting4 := ⟨c2670M,
  GhostNGram.check_neverHalts c2670M c2670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2670t_closed)⟩
noncomputable def c2671M : Machine 4 := unpackMachine4 21321477217
noncomputable def c2671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc337ff1c0373f1c3c43f13fc70313fc3ff00fc003003c30f0cfc00f1
noncomputable def c2671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff00fffce00cc0fff338c0e333bfcdcf34fcd30c8fce
noncomputable def c2671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2671tl c2671tr
noncomputable def c2671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2671t⟩
theorem c2671tl_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671tl.values = true := by
  decide +kernel
theorem c2671tr_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671tr.values = true := by
  decide +kernel
theorem c2671t_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2671tl c2671tr (by decide +kernel) c2671tl_closed c2671tr_closed
noncomputable def c2671 : VerifiedNonhalting4 := ⟨c2671M,
  GhostNGram.check_neverHalts c2671M c2671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2671t_closed)⟩
noncomputable def c2672M : Machine 4 := unpackMachine4 21385477217
noncomputable def c2672tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c4ff0ffc03f000c00f0c3c33f0
noncomputable def c2672tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3700dc334ff1c3c43f1cfc7ff1
noncomputable def c2672tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2672tll c2672tlr
noncomputable def c2672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffc03f30cfc3303fffcef338fce3038fcdff34c323338033
noncomputable def c2672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2672tl c2672tr
noncomputable def c2672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2672t⟩
theorem c2672tll_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tll.values = true := by
  decide +kernel
theorem c2672tlr_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tlr.values = true := by
  decide +kernel
theorem c2672tl_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2672tll c2672tlr (by decide +kernel) c2672tll_closed c2672tlr_closed
theorem c2672tr_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tr.values = true := by
  decide +kernel
theorem c2672t_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2672tl c2672tr (by decide +kernel) c2672tl_closed c2672tr_closed
noncomputable def c2672 : VerifiedNonhalting4 := ⟨c2672M,
  GhostNGram.check_neverHalts c2672M c2672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2672t_closed)⟩
noncomputable def c2673M : Machine 4 := unpackMachine4 21513477217
noncomputable def c2673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc337ff1c0373f1c3c43f13fc70313fc3ff00fc003003c30f0cfc00f1
noncomputable def c2673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff00fffce00cc0fff338c0e333bfcdcf34fcd30c8fce
noncomputable def c2673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2673tl c2673tr
noncomputable def c2673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2673t⟩
theorem c2673tl_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673tl.values = true := by
  decide +kernel
theorem c2673tr_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673tr.values = true := by
  decide +kernel
theorem c2673t_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2673tl c2673tr (by decide +kernel) c2673tl_closed c2673tr_closed
noncomputable def c2673 : VerifiedNonhalting4 := ⟨c2673M,
  GhostNGram.check_neverHalts c2673M c2673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2673t_closed)⟩
noncomputable def c2674M : Machine 4 := unpackMachine4 21577477217
noncomputable def c2674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc337ff1c0373f1c3c43f13fc70313fc3ff00fc003003c30f0cfc00f1
noncomputable def c2674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff00fffce00cc0fff338c0e333bfcdcf34fcd30c8fce
noncomputable def c2674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2674tl c2674tr
noncomputable def c2674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2674t⟩
theorem c2674tl_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674tl.values = true := by
  decide +kernel
theorem c2674tr_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674tr.values = true := by
  decide +kernel
theorem c2674t_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2674tl c2674tr (by decide +kernel) c2674tl_closed c2674tr_closed
noncomputable def c2674 : VerifiedNonhalting4 := ⟨c2674M,
  GhostNGram.check_neverHalts c2674M c2674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2674t_closed)⟩
noncomputable def c2675M : Machine 4 := unpackMachine4 21641477217
noncomputable def c2675tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c4fff0fffc3cff003fc0cff00ffc0f3f0f0fc033f000fc00030303c3c0f030fc3f3f0
noncomputable def c2675tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3f340fcd33f34c3cdf033403cdf0f37c00d3ffc7fff103fc433f13cfc7f3f10ffc4c0cd
noncomputable def c2675tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2675tll c2675tlr
noncomputable def c2675trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc00ccffcefff380fce3cf3bf3ce0ff3bf0ce0c038f0ce303c8ffcdfff373032f03c833ce
noncomputable def c2675trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfffc3ffccffff0fff03ff30ffc0ffff03ff00ff303ff003f3cfcff3f3003fc03ff
noncomputable def c2675tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c2675trl c2675trr
noncomputable def c2675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c2675tl c2675tr
noncomputable def c2675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c2675t⟩
theorem c2675tll_closed : every (GhostNGram.checkLocal c2675M c2675S 2) c2675tll.values = true := by
  decide +kernel
theorem c2675tlr_closed : every (GhostNGram.checkLocal c2675M c2675S 2) c2675tlr.values = true := by
  decide +kernel
theorem c2675tl_closed : every (GhostNGram.checkLocal c2675M c2675S 2) c2675tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2675tll c2675tlr (by decide +kernel) c2675tll_closed c2675tlr_closed
theorem c2675trl_closed : every (GhostNGram.checkLocal c2675M c2675S 2) c2675trl.values = true := by
  decide +kernel
theorem c2675trr_closed : every (GhostNGram.checkLocal c2675M c2675S 2) c2675trr.values = true := by
  decide +kernel
theorem c2675tr_closed : every (GhostNGram.checkLocal c2675M c2675S 2) c2675tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c2675trl c2675trr (by decide +kernel) c2675trl_closed c2675trr_closed
theorem c2675t_closed : every (GhostNGram.checkLocal c2675M c2675S 2) c2675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c2675tl c2675tr (by decide +kernel) c2675tl_closed c2675tr_closed
noncomputable def c2675 : VerifiedNonhalting4 := ⟨c2675M,
  GhostNGram.check_neverHalts c2675M c2675S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2675t_closed)⟩
noncomputable def c2676M : Machine 4 := unpackMachine4 20489493217
noncomputable def c2676tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff0ccfc03ff0cfcc00f300fcc033f00ccc33c3000cc33030000c030300f0c33330
noncomputable def c2676tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c3400cd33034cff130034c30d333c4c0f1033c4cf31330c4c331003c4c3f1
noncomputable def c2676tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c2676tll c2676tlr
noncomputable def c2676trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc8300ecf3cb3f32cc3cb33f2cf0c8cfcdcc0c8c3cd03334cccd03f373332
noncomputable def c2676trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ffccfff303ff33cecff38ccffcc3383f0ecfc38330e0f03b3c0eccc3b3cce
noncomputable def c2676tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c2676trl c2676trr
noncomputable def c2676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2676tl c2676tr
noncomputable def c2676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2676t⟩
theorem c2676tll_closed : every (GhostNGram.checkLocal c2676M c2676S 2) c2676tll.values = true := by
  decide +kernel
theorem c2676tlr_closed : every (GhostNGram.checkLocal c2676M c2676S 2) c2676tlr.values = true := by
  decide +kernel
theorem c2676tl_closed : every (GhostNGram.checkLocal c2676M c2676S 2) c2676tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c2676tll c2676tlr (by decide +kernel) c2676tll_closed c2676tlr_closed
theorem c2676trl_closed : every (GhostNGram.checkLocal c2676M c2676S 2) c2676trl.values = true := by
  decide +kernel
theorem c2676trr_closed : every (GhostNGram.checkLocal c2676M c2676S 2) c2676trr.values = true := by
  decide +kernel
theorem c2676tr_closed : every (GhostNGram.checkLocal c2676M c2676S 2) c2676tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c2676trl c2676trr (by decide +kernel) c2676trl_closed c2676trr_closed
theorem c2676t_closed : every (GhostNGram.checkLocal c2676M c2676S 2) c2676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2676tl c2676tr (by decide +kernel) c2676tl_closed c2676tr_closed
noncomputable def c2676 : VerifiedNonhalting4 := ⟨c2676M,
  GhostNGram.check_neverHalts c2676M c2676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2676t_closed)⟩
noncomputable def c2677M : Machine 4 := unpackMachine4 20617509217
noncomputable def c2677tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x32cc0c80f0d000340c0d03f34cc3133cc43ff0000c033f0300c400f1
noncomputable def c2677tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333fccfff0030c0cc3303ff3ff20c03b3f32cf0c80f32ccfc83c0e
noncomputable def c2677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c2677tl c2677tr
noncomputable def c2677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2677t⟩
theorem c2677tl_closed : every (GhostNGram.checkLocal c2677M c2677S 2) c2677tl.values = true := by
  decide +kernel
theorem c2677tr_closed : every (GhostNGram.checkLocal c2677M c2677S 2) c2677tr.values = true := by
  decide +kernel
theorem c2677t_closed : every (GhostNGram.checkLocal c2677M c2677S 2) c2677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c2677tl c2677tr (by decide +kernel) c2677tl_closed c2677tr_closed
noncomputable def c2677 : VerifiedNonhalting4 := ⟨c2677M,
  GhostNGram.check_neverHalts c2677M c2677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2677t_closed)⟩
noncomputable def c2678M : Machine 4 := unpackMachine4 20681509217
noncomputable def c2678tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc4ccf100fc4c0f133cc400f1033c4cc31cffc0c031ccfc0003000fc033f00ffc0c331
noncomputable def c2678tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33320f0cb3c320c0c80fcd33f37303233334cf0d30334cc0d33fc4c00d30c34c3cd
noncomputable def c2678tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2678tll c2678tlr
noncomputable def c2678trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3b330e03c38030e0f03b3c0e0cc38300eccfcb3ff2cc3c80f320fccb3f32cf3cb300e
noncomputable def c2678trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff333fcc3ff303fc0cc3003fc0cff0ff3833ceccf383cce0c33b30cecf33b3fce
noncomputable def c2678tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c2678trl c2678trr
noncomputable def c2678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c2678tl c2678tr
noncomputable def c2678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2678t⟩
theorem c2678tll_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678tll.values = true := by
  decide +kernel
theorem c2678tlr_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678tlr.values = true := by
  decide +kernel
theorem c2678tl_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2678tll c2678tlr (by decide +kernel) c2678tll_closed c2678tlr_closed
theorem c2678trl_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678trl.values = true := by
  decide +kernel
theorem c2678trr_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678trr.values = true := by
  decide +kernel
theorem c2678tr_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c2678trl c2678trr (by decide +kernel) c2678trl_closed c2678trr_closed
theorem c2678t_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c2678tl c2678tr (by decide +kernel) c2678tl_closed c2678tr_closed
noncomputable def c2678 : VerifiedNonhalting4 := ⟨c2678M,
  GhostNGram.check_neverHalts c2678M c2678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2678t_closed)⟩
noncomputable def c2679M : Machine 4 := unpackMachine4 20745509217
noncomputable def c2679tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc40ff130cc4cf31003c43ff0300c403f0000c00cf00cfc0cc31
noncomputable def c2679tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330320f0c80fcd33f34303230334cccd33034c30d33c34c3cd
noncomputable def c2679tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c2679tll c2679tlr
noncomputable def c2679trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03830ceccfcb3ff20c03b3f32cc3c80f320cccb33320fccb3cf2
noncomputable def c2679trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffcc0ff033fcccff00cfc0f3f0cf383fce0330c00ff
noncomputable def c2679tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c2679trl c2679trr
noncomputable def c2679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2679tl c2679tr
noncomputable def c2679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2679t⟩
theorem c2679tll_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679tll.values = true := by
  decide +kernel
theorem c2679tlr_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679tlr.values = true := by
  decide +kernel
theorem c2679tl_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c2679tll c2679tlr (by decide +kernel) c2679tll_closed c2679tlr_closed
theorem c2679trl_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679trl.values = true := by
  decide +kernel
theorem c2679trr_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679trr.values = true := by
  decide +kernel
theorem c2679tr_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c2679trl c2679trr (by decide +kernel) c2679trl_closed c2679trr_closed
theorem c2679t_closed : every (GhostNGram.checkLocal c2679M c2679S 2) c2679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2679tl c2679tr (by decide +kernel) c2679tl_closed c2679tr_closed
noncomputable def c2679 : VerifiedNonhalting4 := ⟨c2679M,
  GhostNGram.check_neverHalts c2679M c2679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2679t_closed)⟩
noncomputable def c2680M : Machine 4 := unpackMachine4 20873509217
noncomputable def c2680tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf1303c40cf133cc4cc3130cc400f1cffc333f00ffc003f0000c003300cfc0c031
noncomputable def c2680tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0c83c3233f34c3cd03f34303230334c30d33c34c00d03fc4cff133034cccd
noncomputable def c2680tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c2680tll c2680tlr
noncomputable def c2680trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330ecf038330ecc03b3ff20c0383c0ecf3cb3f32cc3c80f320cccb33320fccb33f2
noncomputable def c2680trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ffccfff033fc00ff303fcccffcff3b33ce0ff3b3ccecfc3b30ce0cf380cc3
noncomputable def c2680tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c2680trl c2680trr
noncomputable def c2680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2680tl c2680tr
noncomputable def c2680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2680t⟩
theorem c2680tll_closed : every (GhostNGram.checkLocal c2680M c2680S 2) c2680tll.values = true := by
  decide +kernel
theorem c2680tlr_closed : every (GhostNGram.checkLocal c2680M c2680S 2) c2680tlr.values = true := by
  decide +kernel
theorem c2680tl_closed : every (GhostNGram.checkLocal c2680M c2680S 2) c2680tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c2680tll c2680tlr (by decide +kernel) c2680tll_closed c2680tlr_closed
theorem c2680trl_closed : every (GhostNGram.checkLocal c2680M c2680S 2) c2680trl.values = true := by
  decide +kernel
theorem c2680trr_closed : every (GhostNGram.checkLocal c2680M c2680S 2) c2680trr.values = true := by
  decide +kernel
theorem c2680tr_closed : every (GhostNGram.checkLocal c2680M c2680S 2) c2680tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c2680trl c2680trr (by decide +kernel) c2680trl_closed c2680trr_closed
theorem c2680t_closed : every (GhostNGram.checkLocal c2680M c2680S 2) c2680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2680tl c2680tr (by decide +kernel) c2680tl_closed c2680tr_closed
noncomputable def c2680 : VerifiedNonhalting4 := ⟨c2680M,
  GhostNGram.check_neverHalts c2680M c2680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2680t_closed)⟩
noncomputable def c2681M : Machine 4 := unpackMachine4 20937509217
noncomputable def c2681tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcd33f34cccd03fc4c0cd30f34c03100cc433f0000c003f003fc000f1
noncomputable def c2681tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33fc03ff0ff380cc3303fc3cf20c0383f320ccc80f320c3c833ce
noncomputable def c2681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2681tl c2681tr
noncomputable def c2681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2681t⟩
theorem c2681tl_closed : every (GhostNGram.checkLocal c2681M c2681S 2) c2681tl.values = true := by
  decide +kernel
theorem c2681tr_closed : every (GhostNGram.checkLocal c2681M c2681S 2) c2681tr.values = true := by
  decide +kernel
theorem c2681t_closed : every (GhostNGram.checkLocal c2681M c2681S 2) c2681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2681tl c2681tr (by decide +kernel) c2681tl_closed c2681tr_closed
noncomputable def c2681 : VerifiedNonhalting4 := ⟨c2681M,
  GhostNGram.check_neverHalts c2681M c2681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2681t_closed)⟩
noncomputable def c2682M : Machine 4 := unpackMachine4 21001509217
noncomputable def c2682t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3303fc033203cc8300e003c40fcd000c033f0300c73032
noncomputable def c2682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2682t⟩
theorem c2682t_closed : every (GhostNGram.checkLocal c2682M c2682S 2) c2682t.values = true := by
  decide +kernel
noncomputable def c2682 : VerifiedNonhalting4 := ⟨c2682M,
  GhostNGram.check_neverHalts c2682M c2682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2682t_closed)⟩
noncomputable def c2683M : Machine 4 := unpackMachine4 21065509217
noncomputable def c2683tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccb3f32cf0c80fcdcc0cb333233cc4cc3130cc43ff0000c033f0300c400f1
noncomputable def c2683tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffcc0ff00c0c0cc3333fc3c0e0000f3ff2cf3cb33f20c0380c03
noncomputable def c2683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2683tl c2683tr
noncomputable def c2683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2683t⟩
theorem c2683tl_closed : every (GhostNGram.checkLocal c2683M c2683S 2) c2683tl.values = true := by
  decide +kernel
theorem c2683tr_closed : every (GhostNGram.checkLocal c2683M c2683S 2) c2683tr.values = true := by
  decide +kernel
theorem c2683t_closed : every (GhostNGram.checkLocal c2683M c2683S 2) c2683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2683tl c2683tr (by decide +kernel) c2683tl_closed c2683tr_closed
noncomputable def c2683 : VerifiedNonhalting4 := ⟨c2683M,
  GhostNGram.check_neverHalts c2683M c2683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2683t_closed)⟩
noncomputable def c2684M : Machine 4 := unpackMachine4 21257509217
noncomputable def c2684tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f34c3cd03f34c0cd0cc343f0d3333400f100cc40f3103fc0003000fc033f0300c40ff1
noncomputable def c2684tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ffc0cff00ffc0cf30cf383fce303fc300e0cfc83ff20c3c8333203cc83f320f3c80c0e
noncomputable def c2684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2684tl c2684tr
noncomputable def c2684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2684t⟩
theorem c2684tl_closed : every (GhostNGram.checkLocal c2684M c2684S 2) c2684tl.values = true := by
  decide +kernel
theorem c2684tr_closed : every (GhostNGram.checkLocal c2684M c2684S 2) c2684tr.values = true := by
  decide +kernel
theorem c2684t_closed : every (GhostNGram.checkLocal c2684M c2684S 2) c2684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2684tl c2684tr (by decide +kernel) c2684tl_closed c2684tr_closed
noncomputable def c2684 : VerifiedNonhalting4 := ⟨c2684M,
  GhostNGram.check_neverHalts c2684M c2684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2684t_closed)⟩
noncomputable def c2685M : Machine 4 := unpackMachine4 21321509217
noncomputable def c2685tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c4c3f1003c4c33133cc4c0f1300c43ff0cffc033f0000c003f0ccfc0cc31
noncomputable def c2685tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0cb3c320c0c80fcd33f37303233334cf0d30334cc0d33fc4c00d30c34c3cd
noncomputable def c2685tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2685tll c2685tlr
noncomputable def c2685trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3b330e0f038300ecc03b3c0eccfcb30f2cf3c83f32cccc80f32cfccb3ff2
noncomputable def c2685trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ffccfff033fc00ff303fcccffcff3b33ce0ff3b3ccecfc3b30ce0cf380cf3
noncomputable def c2685tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c2685trl c2685trr
noncomputable def c2685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c2685tl c2685tr
noncomputable def c2685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2685t⟩
theorem c2685tll_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685tll.values = true := by
  decide +kernel
theorem c2685tlr_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685tlr.values = true := by
  decide +kernel
theorem c2685tl_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2685tll c2685tlr (by decide +kernel) c2685tll_closed c2685tlr_closed
theorem c2685trl_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685trl.values = true := by
  decide +kernel
theorem c2685trr_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685trr.values = true := by
  decide +kernel
theorem c2685tr_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c2685trl c2685trr (by decide +kernel) c2685trl_closed c2685trr_closed
theorem c2685t_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c2685tl c2685tr (by decide +kernel) c2685tl_closed c2685tr_closed
noncomputable def c2685 : VerifiedNonhalting4 := ⟨c2685M,
  GhostNGram.check_neverHalts c2685M c2685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2685t_closed)⟩
noncomputable def c2686M : Machine 4 := unpackMachine4 21513509217
noncomputable def c2686tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f34c0cd33334c3cd300c400f1000c003f00cfc00ff1
noncomputable def c2686tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc3fce033ccc0ff0fcc8300ecc0c8333203cc833ce
noncomputable def c2686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2686tl c2686tr
noncomputable def c2686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2686t⟩
theorem c2686tl_closed : every (GhostNGram.checkLocal c2686M c2686S 2) c2686tl.values = true := by
  decide +kernel
theorem c2686tr_closed : every (GhostNGram.checkLocal c2686M c2686S 2) c2686tr.values = true := by
  decide +kernel
theorem c2686t_closed : every (GhostNGram.checkLocal c2686M c2686S 2) c2686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2686tl c2686tr (by decide +kernel) c2686tl_closed c2686tr_closed
noncomputable def c2686 : VerifiedNonhalting4 := ⟨c2686M,
  GhostNGram.check_neverHalts c2686M c2686S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2686t_closed)⟩
noncomputable def c2687M : Machine 4 := unpackMachine4 21577509217
noncomputable def c2687tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f103fc4c33133cc400f10ffc0c031000c003f00cfc0cc31
noncomputable def c2687tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330320f0c80fcd33f34303230334cccd33034c30d33c34c3cd
noncomputable def c2687tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c2687tll c2687tlr
noncomputable def c2687trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e0f03b3cf2ccfcb3ff20fccb3f320cccb333203ccb30f2
noncomputable def c2687trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffc0cff333fcc3ff033cc00ff0f33833ce0ff38c0ff
noncomputable def c2687tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c2687trl c2687trr
noncomputable def c2687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2687tl c2687tr
noncomputable def c2687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2687t⟩
theorem c2687tll_closed : every (GhostNGram.checkLocal c2687M c2687S 2) c2687tll.values = true := by
  decide +kernel
theorem c2687tlr_closed : every (GhostNGram.checkLocal c2687M c2687S 2) c2687tlr.values = true := by
  decide +kernel
theorem c2687tl_closed : every (GhostNGram.checkLocal c2687M c2687S 2) c2687tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c2687tll c2687tlr (by decide +kernel) c2687tll_closed c2687tlr_closed
theorem c2687trl_closed : every (GhostNGram.checkLocal c2687M c2687S 2) c2687trl.values = true := by
  decide +kernel
theorem c2687trr_closed : every (GhostNGram.checkLocal c2687M c2687S 2) c2687trr.values = true := by
  decide +kernel
theorem c2687tr_closed : every (GhostNGram.checkLocal c2687M c2687S 2) c2687tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c2687trl c2687trr (by decide +kernel) c2687trl_closed c2687trr_closed
theorem c2687t_closed : every (GhostNGram.checkLocal c2687M c2687S 2) c2687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2687tl c2687tr (by decide +kernel) c2687tl_closed c2687tr_closed
noncomputable def c2687 : VerifiedNonhalting4 := ⟨c2687M,
  GhostNGram.check_neverHalts c2687M c2687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2687t_closed)⟩
noncomputable def c2688M : Machine 4 := unpackMachine4 21641509217
noncomputable def c2688t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3303fc300e00fc80ff2033cc0fcdcc0c8c031000c033f0003c40f32
noncomputable def c2688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2688t⟩
theorem c2688t_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688t.values = true := by
  decide +kernel
noncomputable def c2688 : VerifiedNonhalting4 := ⟨c2688M,
  GhostNGram.check_neverHalts c2688M c2688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2688t_closed)⟩
noncomputable def c2689M : Machine 4 := unpackMachine4 21705509217
noncomputable def c2689t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccc0ff0c0380cf300fcc0fcdcc0c8c031000c033f0003c40f32
noncomputable def c2689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2689t⟩
theorem c2689t_closed : every (GhostNGram.checkLocal c2689M c2689S 2) c2689t.values = true := by
  decide +kernel
noncomputable def c2689 : VerifiedNonhalting4 := ⟨c2689M,
  GhostNGram.check_neverHalts c2689M c2689S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2689t_closed)⟩
noncomputable def c2690M : Machine 4 := unpackMachine4 20617517217
noncomputable def c2690tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0c80fcd33f34c0cd33fc4c00d30f34c3f1303c403f1300c400300cfc333f0003c40ff1
noncomputable def c2690tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0ff0fc0f3f03ccc0f30030cc0c0f03cff3b33ce0ff3b30cecc03830ce0cf383003
noncomputable def c2690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2690tl c2690tr
noncomputable def c2690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2690t⟩
theorem c2690tl_closed : every (GhostNGram.checkLocal c2690M c2690S 2) c2690tl.values = true := by
  decide +kernel
theorem c2690tr_closed : every (GhostNGram.checkLocal c2690M c2690S 2) c2690tr.values = true := by
  decide +kernel
theorem c2690t_closed : every (GhostNGram.checkLocal c2690M c2690S 2) c2690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2690tl c2690tr (by decide +kernel) c2690tl_closed c2690tr_closed
noncomputable def c2690 : VerifiedNonhalting4 := ⟨c2690M,
  GhostNGram.check_neverHalts c2690M c2690S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2690t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
