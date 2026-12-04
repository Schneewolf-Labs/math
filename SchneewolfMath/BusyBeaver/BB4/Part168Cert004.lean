import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c206M : Machine 4 := unpackMachine4 8903093217
noncomputable def c206tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3000cc03330cccc03c30000c03030cc0c33c30
noncomputable def c206tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf1003c4c0f1033c4c331cfcc0c031330c4cf31
noncomputable def c206tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16176) c206tlll c206tllr
noncomputable def c206tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccd00334c0cd03334c30d33fc4c00d33034cf0d
noncomputable def c206tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0b30c2cf30b330233f373002cf00b3f02
noncomputable def c206tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c206tlrl c206tlrr
noncomputable def c206tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c206tll c206tlr
noncomputable def c206trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ceccc383f0ecfc3b3c0e0c03b300e0f038330e
noncomputable def c206trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f333cccc0f30c3cccc33ccf3b3fce300ccc333
noncomputable def c206trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c206trll c206trlr
noncomputable def c206trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f33fcc3ff3cffcc33f30f3cf3cf330fcf33f3
noncomputable def c206trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3cc3cf03f3ccccf30c3ccf0f3033c03cf
noncomputable def c206trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52239) c206trrl c206trrr
noncomputable def c206tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c206trl c206trr
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212930) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c206t⟩
theorem c206tlll_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tlll.values = true := by
  decide +kernel
theorem c206tllr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tllr.values = true := by
  decide +kernel
theorem c206tll_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16176) c206tlll c206tllr (by decide +kernel) c206tlll_closed c206tllr_closed
theorem c206tlrl_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tlrl.values = true := by
  decide +kernel
theorem c206tlrr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tlrr.values = true := by
  decide +kernel
theorem c206tlr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c206tlrl c206tlrr (by decide +kernel) c206tlrl_closed c206tlrr_closed
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c206tll c206tlr (by decide +kernel) c206tll_closed c206tlr_closed
theorem c206trll_closed : every (GhostNGram.checkLocal c206M c206S 2) c206trll.values = true := by
  decide +kernel
theorem c206trlr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206trlr.values = true := by
  decide +kernel
theorem c206trl_closed : every (GhostNGram.checkLocal c206M c206S 2) c206trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c206trll c206trlr (by decide +kernel) c206trll_closed c206trlr_closed
theorem c206trrl_closed : every (GhostNGram.checkLocal c206M c206S 2) c206trrl.values = true := by
  decide +kernel
theorem c206trrr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206trrr.values = true := by
  decide +kernel
theorem c206trr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52239) c206trrl c206trrr (by decide +kernel) c206trrl_closed c206trrr_closed
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c206trl c206trr (by decide +kernel) c206trl_closed c206trr_closed
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 2) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212930) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 8903101217
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x10655c540005e197150000cab8a04000432e2810000c655c54002de0cac801540000a04002b18cac800000000600002a6f0ca8000b0632b200000003281
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x595e0c65701649bc199caa28009b9b0164c63195c059418c657000b78664e94530000483000a0001438002b19593a000b06564e80550137817
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815529730) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f0c8137832ac6553785e0c8318c6300048000), (unpackWindows 4 3 5 0x15455140028000), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 2) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815529730) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 8903109217
noncomputable def c208tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd03334c00d30fc4cff133c34c031003c43f30000c00f30cfcc00cf1
noncomputable def c208tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc08300e0cc0b33020fc083c02cf008300230f34cfcdcc0080302
noncomputable def c208tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c208tll c208tlr
noncomputable def c208trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf30f3cf30f3303cc30f3033ccc03333ccf33cecc33b3ccecff3800f3
noncomputable def c208trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3ccfcfcffcc03cf30f3c0ff333fcc33f300fccc3f3ccfcc3ff3
noncomputable def c208tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212211) c208trl c208trr
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c208t⟩
theorem c208tll_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tll.values = true := by
  decide +kernel
theorem c208tlr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tlr.values = true := by
  decide +kernel
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c208tll c208tlr (by decide +kernel) c208tll_closed c208tlr_closed
theorem c208trl_closed : every (GhostNGram.checkLocal c208M c208S 2) c208trl.values = true := by
  decide +kernel
theorem c208trr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208trr.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212211) c208trl c208trr (by decide +kernel) c208trl_closed c208trr_closed
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 2) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 8903117217
noncomputable def c209tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30cfcc03330cccc00f300f0c33c30000c03030cc0c00330
noncomputable def c209tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30034ccf130fc4cff1003c4c0f1330c4c33133cc40cf1
noncomputable def c209tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c209tlll c209tllr
noncomputable def c209tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c02ccc08c3cd33f373002303340ccd30c34cf0d00334cccd
noncomputable def c209tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc383c0ecf038330ecff08300ecc30b3cc2ccf0b300e
noncomputable def c209tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c209tlrl c209tlrr
noncomputable def c209tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c209tll c209tlr
noncomputable def c209trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c33cf0cc3033cc0cccc33ccf3b3fcecfc3b30cecf338c033
noncomputable def c209trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ccc0f30c3cf30f333ccc3f3330ccc3333ccccf3f33
noncomputable def c209trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c209trll c209trlr
noncomputable def c209trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff33003c0ff333fcc3ff330fcc33f30f3cf3cf300fcf33f3
noncomputable def c209trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3c03cf30f3c0fcf3033c0ccf30c3ccf0f0033ccccf
noncomputable def c209trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52239) c209trrl c209trrr
noncomputable def c209tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c209trl c209trr
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c209t⟩
theorem c209tlll_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tlll.values = true := by
  decide +kernel
theorem c209tllr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tllr.values = true := by
  decide +kernel
theorem c209tll_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c209tlll c209tllr (by decide +kernel) c209tlll_closed c209tllr_closed
theorem c209tlrl_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tlrl.values = true := by
  decide +kernel
theorem c209tlrr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tlrr.values = true := by
  decide +kernel
theorem c209tlr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c209tlrl c209tlrr (by decide +kernel) c209tlrl_closed c209tlrr_closed
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c209tll c209tlr (by decide +kernel) c209tll_closed c209tlr_closed
theorem c209trll_closed : every (GhostNGram.checkLocal c209M c209S 2) c209trll.values = true := by
  decide +kernel
theorem c209trlr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209trlr.values = true := by
  decide +kernel
theorem c209trl_closed : every (GhostNGram.checkLocal c209M c209S 2) c209trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c209trll c209trlr (by decide +kernel) c209trll_closed c209trlr_closed
theorem c209trrl_closed : every (GhostNGram.checkLocal c209M c209S 2) c209trrl.values = true := by
  decide +kernel
theorem c209trrr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209trrr.values = true := by
  decide +kernel
theorem c209trr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52239) c209trrl c209trrr (by decide +kernel) c209trrl_closed c209trrr_closed
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c209trl c209trr (by decide +kernel) c209trl_closed c209trr_closed
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 2) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 8903149217
noncomputable def c210tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f40cf130fc4c03dcfcc0c031000c00f300fcc000f1
noncomputable def c210tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f3c30f3cc3cc03cfcfc3b30cecc008300e0fc38c033
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 4 3 2 0xcc3300), c210t⟩
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tl.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tr.values = true := by
  decide +kernel
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 2) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 8903173217
noncomputable def c211tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc03cf0cf3c003f0cfcc030f0000c00f300fcc330f0
noncomputable def c211tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f4c3f103fc4cff1300c400f103fc03ff0cffc00cf1
noncomputable def c211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c211tll c211tlr
noncomputable def c211trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc38cffdcc008300e00ff4c3fd303f40cfd333f40ffd
noncomputable def c211trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f3c30f3cc3cc03cf0ff3b3fcecf33833ceccf38c033
noncomputable def c211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c211trl c211trr
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c211t⟩
theorem c211tll_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tll.values = true := by
  decide +kernel
theorem c211tlr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tlr.values = true := by
  decide +kernel
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c211tll c211tlr (by decide +kernel) c211tll_closed c211tlr_closed
theorem c211trl_closed : every (GhostNGram.checkLocal c211M c211S 2) c211trl.values = true := by
  decide +kernel
theorem c211trr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211trr.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c211trl c211trr (by decide +kernel) c211trl_closed c211trr_closed
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 2) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 8903181217
noncomputable def c212tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f1cc3c4c031f00c400f1cfcc0ff30000c00f300fcc3ff30
noncomputable def c212tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc403f130fc7c3f1cf3c4fcf1fc3c40cf10f3c7fcf1
noncomputable def c212tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c212tlll c212tllr
noncomputable def c212tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f73ff13ffc7fff133fc7cff13cfc7f3f103fc43ff1
noncomputable def c212tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3f7ccfd0f3f73cfdf03f40cfd33cf7cf3d303f4ccfd
noncomputable def c212tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c212tlrl c212tlrr
noncomputable def c212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c212tll c212tlr
noncomputable def c212trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3ff7f3fd03ff4cffd0cff733fd00ff4c3fdf0ff4f3fd
noncomputable def c212trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc3bf00e0fc38ff0ecc008300ecfff4fffdffff4f00e
noncomputable def c212trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c212trll c212trlr
noncomputable def c212trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf3bfcce0cf3b33ce0f33b3ccecc338f0cefc338fcce
noncomputable def c212trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f3f30f300f3cc3cffff38c0330ff3b3fce3ff3830f3
noncomputable def c212trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c212trrl c212trrr
noncomputable def c212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c212trl c212trr
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261373) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 7 3 2 0x3f3f30fc300), c212t⟩
theorem c212tlll_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tlll.values = true := by
  decide +kernel
theorem c212tllr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tllr.values = true := by
  decide +kernel
theorem c212tll_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c212tlll c212tllr (by decide +kernel) c212tlll_closed c212tllr_closed
theorem c212tlrl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tlrl.values = true := by
  decide +kernel
theorem c212tlrr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tlrr.values = true := by
  decide +kernel
theorem c212tlr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c212tlrl c212tlrr (by decide +kernel) c212tlrl_closed c212tlrr_closed
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c212tll c212tlr (by decide +kernel) c212tll_closed c212tlr_closed
theorem c212trll_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trll.values = true := by
  decide +kernel
theorem c212trlr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trlr.values = true := by
  decide +kernel
theorem c212trl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c212trll c212trlr (by decide +kernel) c212trll_closed c212trlr_closed
theorem c212trrl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trrl.values = true := by
  decide +kernel
theorem c212trrr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trrr.values = true := by
  decide +kernel
theorem c212trr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c212trrl c212trrr (by decide +kernel) c212trrl_closed c212trrr_closed
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c212trl c212trr (by decide +kernel) c212trl_closed c212trr_closed
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 2) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261373) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 8903189217
noncomputable def c213tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc03330cccc00f300f0c33c30000c03030cc0c00330
noncomputable def c213tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc40cf1333c4c3f133cc400f1300c4cc3130cc4c0f1
noncomputable def c213tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212784) c213tlll c213tllr
noncomputable def c213tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc008ccfd30ff4cffd003f4c0fd330f4c33d33cf40cfd
noncomputable def c213tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c2cf30803c20cf0b30c2ccc0b3f020c3083cc2
noncomputable def c213tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c213tlrl c213tlrr
noncomputable def c213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c213tll c213tlr
noncomputable def c213trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33b330e0fc3b3f0e0f03b3c0ecff08300ecc038330e
noncomputable def c213trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f333cccc0f30c3cccc33ccf3b3fce300ccc333
noncomputable def c213trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c213trll c213trlr
noncomputable def c213trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3303c3ff3cffccc00f0cfcf33f30f3cf3cf330fcccff3
noncomputable def c213trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf00f3cc3cf03f3c0ccf33c3c00cf3033ccccf
noncomputable def c213trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49935) c213trrl c213trrr
noncomputable def c213tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c213trl c213trr
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c213t⟩
theorem c213tlll_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tlll.values = true := by
  decide +kernel
theorem c213tllr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tllr.values = true := by
  decide +kernel
theorem c213tll_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212784) c213tlll c213tllr (by decide +kernel) c213tlll_closed c213tllr_closed
theorem c213tlrl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tlrl.values = true := by
  decide +kernel
theorem c213tlrr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tlrr.values = true := by
  decide +kernel
theorem c213tlr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c213tlrl c213tlrr (by decide +kernel) c213tlrl_closed c213tlrr_closed
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c213tll c213tlr (by decide +kernel) c213tll_closed c213tlr_closed
theorem c213trll_closed : every (GhostNGram.checkLocal c213M c213S 2) c213trll.values = true := by
  decide +kernel
theorem c213trlr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213trlr.values = true := by
  decide +kernel
theorem c213trl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c213trll c213trlr (by decide +kernel) c213trll_closed c213trlr_closed
theorem c213trrl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213trrl.values = true := by
  decide +kernel
theorem c213trrr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213trrr.values = true := by
  decide +kernel
theorem c213trr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49935) c213trrl c213trrr (by decide +kernel) c213trrl_closed c213trrr_closed
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c213trl c213trr (by decide +kernel) c213trl_closed c213trr_closed
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 2) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 8903197217
noncomputable def c214tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff1003c40cf130fc73f30000c00f300fcc0c031
noncomputable def c214tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0e33ff730020c038ccfd33cf4c0fd033f4c3fd
noncomputable def c214tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c214tll c214tlr
noncomputable def c214trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cc3cc3cf3cf3ccc033cf33b33cecff3830f3
noncomputable def c214trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3cc3cf03f3f3ff3ccfcc0ff30ffcc03cf
noncomputable def c214tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c214trl c214trr
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c214t⟩
theorem c214tll_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tll.values = true := by
  decide +kernel
theorem c214tlr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tlr.values = true := by
  decide +kernel
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c214tll c214tlr (by decide +kernel) c214tll_closed c214tlr_closed
theorem c214trl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trl.values = true := by
  decide +kernel
theorem c214trr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trr.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c214trl c214trr (by decide +kernel) c214trl_closed c214trr_closed
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 2) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 11463045217
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e0c0b3023c0b0f100c303103c4c02
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cff30f3c3f303cf0f333cf3f3
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 15303045237
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff303b03333cc0f1c3c4ccc00c300cc0c4c02
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 15303045277
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcfff033c038c0e33cc0f1c3c403100c0cccc0c4c02
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 15303045377
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcfff0330c3b30e33cf0f1300b03100c0ccc03c4c0e
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 15303045477
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcf3c0cccf30ffcc0ec3c4c02c0c403033f3cfc03c7c0e
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 17863053217
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff333b03333cf00d30080f100c3031c3c4c0e
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 17863093217
noncomputable def c221tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303c40cf130cc4c031330c400f10ccc33c3000cc33030000c030300f0c33330
noncomputable def c221tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cc20c03b3302cc00b3c02cc308c0cd03334c30d30034cc0d00334cccd
noncomputable def c221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c221tll c221tlr
noncomputable def c221trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cccc0f3300cc33ceccf38cc330f33830cecc338330e0f03b3c0eccc3b3cce
noncomputable def c221trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff33ffc03ff330fcc33f30ffc33f3ccfcc3cf3cc3ccccf3cf3ccc03f
noncomputable def c221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c221trl c221trr
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0xcc3300), c221t⟩
theorem c221tll_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tll.values = true := by
  decide +kernel
theorem c221tlr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tlr.values = true := by
  decide +kernel
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c221tll c221tlr (by decide +kernel) c221tll_closed c221tlr_closed
theorem c221trl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221trl.values = true := by
  decide +kernel
theorem c221trr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221trr.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c221trl c221trr (by decide +kernel) c221trl_closed c221trr_closed
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 2) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 17863173217
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303f403fd03fc4c031003c4c03d0ffc333f003fc330f0000c030f00cfc33ff0
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff30ffc30f30ff38c033cc3cc30cecc33b300203ff4cffd0c03833ce
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 2) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 21703061217
noncomputable def c223tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c40ff1300c7fff0000c400f1cffc3cff00ffc30ff0000c00ff033fc0fff0
noncomputable def c223tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0cd00f3700cdc003400cd30334fff1fffc43ff133fc7cff1cffc4000d
noncomputable def c223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200689) c223tll c223tlr
noncomputable def c223trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03833ce0c008ffcdfff3730020ff34cfcdf3f340fcd30f37c3cdc3f373fcd
noncomputable def c223trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3fff0ffc03ff0c3cf30f3c0ffcffcefff383fce3cf3bf3cecff38c033
noncomputable def c223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c223trl c223trr
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c223t⟩
theorem c223tll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tll.values = true := by
  decide +kernel
theorem c223tlr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlr.values = true := by
  decide +kernel
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200689) c223tll c223tlr (by decide +kernel) c223tll_closed c223tlr_closed
theorem c223trl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trl.values = true := by
  decide +kernel
theorem c223trr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trr.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c223trl c223trr (by decide +kernel) c223trl_closed c223trr_closed
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 2) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 21703069217
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6266f556514c000120c002800050e2a8a0000c0b9ac000030262b800275380004df561557340003094055000028100000000600002a66faa80000000ca040c50133e3d
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x62b899c6fac0c54e378f300191bc6eac0005e378b3573404ce38c05501337972a8a002666c0005e29483000094a520c000452948300011bc520f9ac000999b
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3677297312899) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x178de71b81338de299c5337de298a5294a40048000), (unpackWindows 9 3 5 0x315c5735cd60006018a015455140028000), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 2) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3677297312899) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 21703093217
noncomputable def c225tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30cfcc03330cccc00f300f0c33c30000c03030cc0c00330
noncomputable def c225tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c43ff0cffc0c0310cfc333f0cc3c03cf0cf3c00ff0
noncomputable def c225tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12528) c225tlll c225tllr
noncomputable def c225tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0d30c340ff133fc4c00d033c4ccf133cc400f1303c4c3f1
noncomputable def c225tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0080fcd33f3730023333403cd00334c0cd03334c3cd
noncomputable def c225tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c225tlrl c225tlrr
noncomputable def c225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c225tll c225tlr
noncomputable def c225trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330eccc3b300e0f03b3c0eccf0b3fc2cfc0b30c2cf308300e
noncomputable def c225trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ccf3fce300cccc330cf3b33cecfc3b30cecf3383fce
noncomputable def c225trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c225trll c225trlr
noncomputable def c225trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff30ffccc3f30cfcf33f3333cc3cf3303cc30f3cc3cf3cf3
noncomputable def c225trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffc03ff30ffc0fff33cfcc0ff300fccc3f30cfcccff
noncomputable def c225trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212979) c225trrl c225trrr
noncomputable def c225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53043) c225trl c225trr
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c225t⟩
theorem c225tlll_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tlll.values = true := by
  decide +kernel
theorem c225tllr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tllr.values = true := by
  decide +kernel
theorem c225tll_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12528) c225tlll c225tllr (by decide +kernel) c225tlll_closed c225tllr_closed
theorem c225tlrl_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tlrl.values = true := by
  decide +kernel
theorem c225tlrr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tlrr.values = true := by
  decide +kernel
theorem c225tlr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c225tlrl c225tlrr (by decide +kernel) c225tlrl_closed c225tlrr_closed
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c225tll c225tlr (by decide +kernel) c225tll_closed c225tlr_closed
theorem c225trll_closed : every (GhostNGram.checkLocal c225M c225S 2) c225trll.values = true := by
  decide +kernel
theorem c225trlr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225trlr.values = true := by
  decide +kernel
theorem c225trl_closed : every (GhostNGram.checkLocal c225M c225S 2) c225trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c225trll c225trlr (by decide +kernel) c225trll_closed c225trlr_closed
theorem c225trrl_closed : every (GhostNGram.checkLocal c225M c225S 2) c225trrl.values = true := by
  decide +kernel
theorem c225trrr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225trrr.values = true := by
  decide +kernel
theorem c225trr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212979) c225trrl c225trrr (by decide +kernel) c225trrl_closed c225trrr_closed
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53043) c225trl c225trr (by decide +kernel) c225trl_closed c225trr_closed
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 2) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 21703101217
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x116d5c540005e397150000dab8a04000472e2810000d6d5c54002de2dac801540000a04002b5adac800000000600002a6f1ca8000b16b6b200000003281
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x595e2d6d701649bc5b9caa28009b9b0164d6b5b5c05945ad6d7000b78e64e94530000483000a0001438002b5b593a000b16d64e80550137897
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815529730) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f1c81378b6ad6d5378de2d8b5ad6b40048000), (unpackWindows 4 3 5 0x15455140028000), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 2) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815529730) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 21703109217
noncomputable def c227tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cd003c40ff1303373ff0000c00ff00ffc0c031
noncomputable def c227tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0383f02cfc0b330233f3730020cc080f02
noncomputable def c227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c227tll c227tlr
noncomputable def c227trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcc03f330fcc30f30ff38c033303cf30f3
noncomputable def c227trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc3ff03fff3ff303fcccff30ffcc03ff
noncomputable def c227tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c227trl c227trr
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c227t⟩
theorem c227tll_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tll.values = true := by
  decide +kernel
theorem c227tlr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tlr.values = true := by
  decide +kernel
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c227tll c227tlr (by decide +kernel) c227tll_closed c227tlr_closed
theorem c227trl_closed : every (GhostNGram.checkLocal c227M c227S 2) c227trl.values = true := by
  decide +kernel
theorem c227trr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227trr.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c227trl c227trr (by decide +kernel) c227trl_closed c227trr_closed
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 2) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 21703117217
noncomputable def c228tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c43ff0cffc333f0000c003f00cfc00ff0
noncomputable def c228tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc038cfcdcc008c3cd03fc4c0cd333340fcd
noncomputable def c228tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c228tll c228tlr
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30ffcccff00ffc0ff3033cc03f3033fc30f30fccf3f33ccccc3fce300cc333303ccf30f3
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c228t⟩
theorem c228tll_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tll.values = true := by
  decide +kernel
theorem c228tlr_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tlr.values = true := by
  decide +kernel
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c228tll c228tlr (by decide +kernel) c228tll_closed c228tlr_closed
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 2) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 21703149217
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff4cffd300f4c0fd30ff4c031003c43ff0000c00ff0cffc00ff1
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcc3ff300cc30f3cc3cf33ce0ff3b30ce0c03b300e0cf3b3fce
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 2) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 21703173217
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd30ff4c031003c40ff103fc03ff0000c033f0ccfc33ff0
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ffc30f3cc3cc03ff0cf383fce33ff730020c038c033
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 2) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 21703181217
noncomputable def c231tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c433f1f00c400f13c3c4fff0fffc03ff0000c00ff0cffc0c031
noncomputable def c231tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fd30ff7fff1f00f4c0fd0ffc73ff13cfc7f3f103fc4fff1
noncomputable def c231tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c231tll c231tlr
noncomputable def c231trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33bf0cecc008300efc03b3ffd3fff7cffd03ff4cffd0fff7fffd
noncomputable def c231trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fff0ffc30f3cc3cc03ff3ff3bffce3cf3bf3ce0ff38c033
noncomputable def c231tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c231trl c231trr
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c231t⟩
theorem c231tll_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tll.values = true := by
  decide +kernel
theorem c231tlr_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tlr.values = true := by
  decide +kernel
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c231tll c231tlr (by decide +kernel) c231tll_closed c231tlr_closed
theorem c231trl_closed : every (GhostNGram.checkLocal c231M c231S 2) c231trl.values = true := by
  decide +kernel
theorem c231trr_closed : every (GhostNGram.checkLocal c231M c231S 2) c231trr.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c231trl c231trr (by decide +kernel) c231trl_closed c231trr_closed
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 2) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 21703189217
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c233ff7300230ff40ff1303f40ffd300c43ff0cffc333f0000c033f003fc000f1
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff00fff30f3303fcc3ff300cc33ce0ff3b3fc203f083fc20c03830f3
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 2) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 21703197217
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330020c0380ffd303f4c3fd33ff4c031003c43ff0000c00ff0cffc00ff1
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff33ffc03ff0ffcf3ff330ffc33f3ccfcc30f30ff38c033cc3cc0ff3
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 2) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 24263045217
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff33ccc0ec0cc0ffcf08c020f080f100c3031c3c4fc2
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 7365277
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ef03800233c7cf1300b03103c400c00c3030c0330f1
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 199365297
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf038003300bcf10008c0ec3c703103c400c00c3030c030cf1
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 391365297
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0e000cc0233c7cf1303b03103c400c00c3030c0330f1
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 519437297
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc002cc00800f1330c4c33100334cc0c30c303c30000c0303030030c031
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c0f00c3c000f0c0300c0f30c20c038c3023300b3c02ccc083c0e
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 2) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 519493297
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc4c00c300c400f10cfc00ff0000c0303000fc03ff0
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc000c300e0cf383fce33ff4c002303f4c3fd03ff73002
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 2) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 519517297
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfd30008cf31300c4cc31003c4c00c330300c30000c030300f0c0cf0c
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3c0f0f0c030f03b0003c3c0f3f02ccf080f023300b3c0233c08300e
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 2) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 4423365297
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30030003c300ec000cc003003c40002000c0c00c300c73002
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 2) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 8263365297
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f00033000c3003003c73002000c0c00c300c4300e
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 2) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 9543365297
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c703130c4c0c00c000cc030031
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc03003c003300bc02303b003
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 10823365297
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30030003c300ec000cc003003c40002000c0c00c300c73002
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 2) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 22343365297
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff00033000c3003003c73002000c0c00c300c4300e
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 2) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 23623365297
noncomputable def c246tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4c031330c4c33133030030c000c0033030030c30c
noncomputable def c246tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300e0c30b30c20c03b3302033c73002cf00800c2
noncomputable def c246tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c246tll c246tlr
noncomputable def c246trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c030c00f30030300f0003cf038330e0000cc003
noncomputable def c246trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f0030f00c3000ff03030f00f3c0300c0cc303
noncomputable def c246tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52227) c246trl c246trr
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c246t⟩
theorem c246tll_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tll.values = true := by
  decide +kernel
theorem c246tlr_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tlr.values = true := by
  decide +kernel
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c246tll c246tlr (by decide +kernel) c246tll_closed c246tlr_closed
theorem c246trl_closed : every (GhostNGram.checkLocal c246M c246S 2) c246trl.values = true := by
  decide +kernel
theorem c246trr_closed : every (GhostNGram.checkLocal c246M c246S 2) c246trr.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52227) c246trl c246trr (by decide +kernel) c246trl_closed c246trr_closed
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 2) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 711413297
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf1f03c40cf1c03c4c031003c4c0f130030c330f0cc00330000c03030c0cc3c00c
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300333cc3bf30e0cc38300ecc03b330ec0337fcf1003373cf1f33c43cf13f3c73002
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 2) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 711421297
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc4f313c330310cc4c0c0c3000c00c0c30c03330c
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccc0e00cf0333008cc2c3c40cdc337cc2
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 711501297
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf1c03303100c0c3000300f1
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0e333bccec3f4c02ffc703d03f4c0e
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 1031373297
noncomputable def c250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c400c00c00f0c3c300c
noncomputable def c250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccef338c023fc7ff1c034c0e
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c250t⟩
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  decide +kernel
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 1031397297
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c400c00c00f0c3c300c
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccef338c023fc7ff1c034c0e
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 1159373297
noncomputable def c252tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x1000064c21b000000006593134014a5e001964c4d01d297800659313405e054a0000063850000014001931b280000000000000c00a5e07800000030000014a0000063850a5e054001931b28
noncomputable def c252tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x14a5e00000007994a5dd2800196573114a5e001931b4155d29780064c6d0550000006593131404000000064c6d01500014a00000014057815280000005010000000000031404000528001965731
noncomputable def c252tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 747038986263005292) c252tll c252tlr
noncomputable def c252trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x2978100006593088000014000000a0e2978150000002838000040001964c225dd2976593137604014a1400000060214a5e000000355e5d2978000000d5790052976593137606054a14000000602
noncomputable def c252trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x5e040800001964cc014a3800000191b81528e000000646c00102000006593374a5dd01964c2938014a5c0000660665e054a00001930e8000014065930a4e14a5dd01964c2939774a5c000066066
noncomputable def c252tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 90709709704250) c252trl c252trr
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2101342642540387941) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 6 0x65900001901964c00064c000000), (unpackWindows 14 4 6 0x74a5e014a5e074a5dd14a5dd5dd29700529729781529781000001029774a5e054a00014a000005000000), c252t⟩
theorem c252tll_closed : every (GhostNGram.checkLocal c252M c252S 3) c252tll.values = true := by
  decide +kernel
theorem c252tlr_closed : every (GhostNGram.checkLocal c252M c252S 3) c252tlr.values = true := by
  decide +kernel
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 3) c252tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 747038986263005292) c252tll c252tlr (by decide +kernel) c252tll_closed c252tlr_closed
theorem c252trl_closed : every (GhostNGram.checkLocal c252M c252S 3) c252trl.values = true := by
  decide +kernel
theorem c252trr_closed : every (GhostNGram.checkLocal c252M c252S 3) c252trr.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 3) c252tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 90709709704250) c252trl c252trr (by decide +kernel) c252trl_closed c252trr_closed
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 3) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2101342642540387941) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 1159437297
noncomputable def c253tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c30c333f3030030cc0ccccc00f30000c003300ccc03f30
noncomputable def c253tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff1000340cf1333c4c3f133cc400f1300c4cc3130cc4c0f1
noncomputable def c253tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53004) c253tlll c253tllr
noncomputable def c253tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0d30334c30d03c370f0d33034030d300340c0dc3037030d
noncomputable def c253tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c2cc30b3f0200308c0c2cc00b3c0233334c3cd33f373302
noncomputable def c253tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c253tlrl c253tlrr
noncomputable def c253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c253tll c253tlr
noncomputable def c253trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0ecf03b3fc20c03b300e30f0b33c23330b3cc200f08cfc2
noncomputable def c253trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cecff380cce3333b3cce00338c0ceccc383f0ecfc3b30ce
noncomputable def c253trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c253trll c253trlr
noncomputable def c253trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333c0ccccc330f0cf3c33cc0cc0c33c00ccc0330c0cf0c33
noncomputable def c253trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fcc0cf3c33cf03f3cfccc00f3ccccf0f330fccf00f3
noncomputable def c253trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13107) c253trrl c253trrr
noncomputable def c253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c253trl c253trr
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c253t⟩
theorem c253tlll_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tlll.values = true := by
  decide +kernel
theorem c253tllr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tllr.values = true := by
  decide +kernel
theorem c253tll_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53004) c253tlll c253tllr (by decide +kernel) c253tlll_closed c253tllr_closed
theorem c253tlrl_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tlrl.values = true := by
  decide +kernel
theorem c253tlrr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tlrr.values = true := by
  decide +kernel
theorem c253tlr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c253tlrl c253tlrr (by decide +kernel) c253tlrl_closed c253tlrr_closed
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c253tll c253tlr (by decide +kernel) c253tll_closed c253tlr_closed
theorem c253trll_closed : every (GhostNGram.checkLocal c253M c253S 2) c253trll.values = true := by
  decide +kernel
theorem c253trlr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253trlr.values = true := by
  decide +kernel
theorem c253trl_closed : every (GhostNGram.checkLocal c253M c253S 2) c253trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c253trll c253trlr (by decide +kernel) c253trll_closed c253trlr_closed
theorem c253trrl_closed : every (GhostNGram.checkLocal c253M c253S 2) c253trrl.values = true := by
  decide +kernel
theorem c253trrr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253trrr.values = true := by
  decide +kernel
theorem c253trr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13107) c253trrl c253trrr (by decide +kernel) c253trrl_closed c253trrr_closed
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c253trl c253trr (by decide +kernel) c253trl_closed c253trr_closed
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 2) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 1159493297
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff1303f4c00c300c400f10cfc00ff0000c0333000fc03ff0
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00cc300e0cf383fce33ff73002333f4c3fd03ff4c0c2
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 2) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
