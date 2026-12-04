import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
noncomputable def c1806M : Machine 4 := unpackMachine4 835899437
noncomputable def c1806tlllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8a920001231294800048c525200012322a4800018000000000601294800018052520000600d150000180
noncomputable def c1806tllllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 3 7 0x22a4806c9b04a5201b26c1494806c9b08a92000e6c129480039b05252000e6c291500039b0
noncomputable def c1806tllll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2823135691916) c1806tlllll c1806tllllr
noncomputable def c1806tlllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 3 7 0x22a4b18c9b04a52c6326c1494b18c9b08a9236326c12948d8c9b0525236326c29150d8c9b0
noncomputable def c1806tlllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 3 7 0x22a48e6c9b04a5239b26c14948e6c9b08a9336326c1294cd8c9b0525336326c29154d8c9b0
noncomputable def c1806tlllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2823187646896) c1806tlllrl c1806tlllrr
noncomputable def c1806tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2823136135600) c1806tllll c1806tlllr
noncomputable def c1806tllrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa45539b26c1494ce6c9b08a9339b26c2915326c9b04a52c9b26c1494b26c9b08a92c9b26c1294ce6c9b0
noncomputable def c1806tllrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 3 7 0x29150d939b05252364e6c22a48d939b0a45401ce6c149480739b08a9201ce6c12948d939b0
noncomputable def c1806tllrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1276813719984) c1806tllrll c1806tllrlr
noncomputable def c1806tllrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 3 7 0x29154d939b05253364e6c22a4cd939b0a454c64e6c1494b1939b08a92c64e6c1294cd939b0
noncomputable def c1806tllrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 3 7 0x291532739b05252c9ce6c22a4b2739b0a45439ce6c14948e739b08a9239ce6c1294b2739b0
noncomputable def c1806tllrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1276828400048) c1806tllrrl c1806tllrrr
noncomputable def c1806tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1276865231280) c1806tllrl c1806tllrr
noncomputable def c1806tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2823150815664) c1806tlll c1806tllr
noncomputable def c1806tlrlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4a5201b13322a480034cca454000d33129480034cc525339ce6c22a4ce739b0a45539ce6c149480034cc
noncomputable def c1806tlrllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 3 7 0x1294b18c4cc8a9236313329150d8c4cc4a5236313322a4806c4cca45401b13314948d8c4cc
noncomputable def c1806tlrll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1414252643532) c1806tlrlll c1806tlrllr
noncomputable def c1806tlrlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 3 7 0x12948e6c4cc8a9336313329154d8c4cc4a5336313322a4b18c4cca454c631331494cd8c4cc
noncomputable def c1806tlrlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 3 7 0x1294ce6c4cc8a92c9b1332915326c4cc4a52c9b13322a48e6c4cca45439b1331494b26c4cc
noncomputable def c1806tlrlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1414267323596) c1806tlrlrl c1806tlrlrr
noncomputable def c1806tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1414304154828) c1806tlrll c1806tlrlr
noncomputable def c1806tlrrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5252364d33291500734cc4a52364d33149480734cc8a9339b13329154e6c4cc4a5201cd3322a480734cc
noncomputable def c1806tlrrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 3 7 0x1494cd934cca454c64d331294cd934cc5252c64d3329150d934cc4a52c64d3322a4b1934cc
noncomputable def c1806tlrrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2380634076364) c1806tlrrll c1806tlrrlr
noncomputable def c1806tlrrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 3 7 0x1494b2734cca45439cd331294b2734cc525239cd3329154d934cc4a5239cd3322a48e734cc
noncomputable def c1806tlrrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 3 7 0x14c006c7d8a45539cd33006c00037d8525339cd33291532734cc4a5339cd3322a4ce734cc
noncomputable def c1806tlrrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2380672742604) c1806tlrrrl c1806tlrrrr
noncomputable def c1806tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2380701185228) c1806tlrrl c1806tlrrr
noncomputable def c1806tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1414334432460) c1806tlrl c1806tlrr
noncomputable def c1806tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1276895508912) c1806tll c1806tlr
noncomputable def c1806trllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x530c64df6014c00737d80530364df6014c326c7d80530c631f6014c4d8c7d8053039b1f6014c4e6c7d8
noncomputable def c1806trlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 3 7 0x22a480036254a52000d8954948003625053139cdf6014c0e737d80530c9cdf600000003201
noncomputable def c1806trlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89201915864) c1806trllll c1806trlllr
noncomputable def c1806trllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 3 7 0x22a48d8c6254a5236318954948d8c6258a9201b1895294806c625525201b1896915006c625
noncomputable def c1806trllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 3 7 0x22a4cd8c6254a533631895494cd8c6258a92c631895294b18c6255252c631896915318c625
noncomputable def c1806trllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2823149897253) c1806trllrl c1806trllrr
noncomputable def c1806trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2823135704613) c1806trlll c1806trllr
noncomputable def c1806trlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa454c9b1895494b26c6258a92c9b18969150e6c6254a5239b18954948e6c6258a9239b1895294b26c625
noncomputable def c1806trlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 3 7 0x29150073625525201cd8962a48073625a45539b1895494ce6c6258a9339b18952948073625
noncomputable def c1806trlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1276895479333) c1806trlrll c1806trlrlr
noncomputable def c1806trlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 3 7 0x291531936255252c64d8962a4b193625a454364d8954948d936258a92364d895294b193625
noncomputable def c1806trlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 3 7 0x29150e73625525239cd8962a48e73625a455364d895494cd936258a93364d8952948e73625
noncomputable def c1806trlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1276894590501) c1806trlrrl c1806trlrrr
noncomputable def c1806trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1276827481637) c1806trlrl c1806trlrr
noncomputable def c1806trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2823217006117) c1806trll c1806trlr
noncomputable def c1806trrlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1a2000eca62a4ce73625a45539cd895294ce736255252c9cd8962a4b273625a454c9cd895494ce73625
noncomputable def c1806trrllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 3 7 0x1488073b290522c9b2ca4148ce6cb2905233632ca41488d8cb290522c632ca41488e6cb29
noncomputable def c1806trrll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 88181492521) c1806trrlll c1806trrllr
noncomputable def c1806trrlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 3 7 0xa0d8fb61052339ceca4003006fb61052239ceca4148b193b290523364eca4148b273b29
noncomputable def c1806trrlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 3 7 0xdf6a1a00000190c08068800050e0028c9bed8400a4d8fb61002839bed8400a4e6fb61
noncomputable def c1806trrlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2736323425) c1806trrlrl c1806trrlrr
noncomputable def c1806trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 88195283753) c1806trrll c1806trrlr
noncomputable def c1806trrrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 3 7 0x148ce6c53e052239b14f8148b26c53e0522c6314f8148806c53e052236314f8148cd8c53e
noncomputable def c1806trrrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 3 7 0x30076c460522c9cd4f8148ce7353e0523364d4f81488d9353e0522c64d4f81488e7353e
noncomputable def c1806trrrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 88181519678) c1806trrrll c1806trrrlr
noncomputable def c1806trrrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 3 7 0x4df6a52002939db11800031f6a52002839db11800a3196c460029365b11800a3276c46
noncomputable def c1806trrrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 3 7 0xa4e6f8db002839be36c00a326f8db0028c63e36c00a006f8db0028363e36c00a4d8f8db
noncomputable def c1806trrrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805320851) c1806trrrrl c1806trrrrr
noncomputable def c1806trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2698603590) c1806trrrl c1806trrrr
noncomputable def c1806trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 88181060926) c1806trrl c1806trrr
noncomputable def c1806tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1276866147877) c1806trl c1806trr
noncomputable def c1806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89134778328) c1806tl c1806tr
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 23 3 5 0x139cd9398e739b26c64c6c980739cdec9bc737cd8f631e363c037ce6c64d839b26c6318c1b1801b00018000), (unpackWindows 9 3 5 0x14052203469154549525294a40030000), c1806t⟩
end SchneewolfMath.BusyBeaver.BB4.Part130

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
theorem c1806tlllll_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tlllll.values = true := by
  decide +kernel
theorem c1806tllllr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tllllr.values = true := by
  decide +kernel
theorem c1806tllll_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tllll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2823135691916) c1806tlllll c1806tllllr (by decide +kernel) c1806tlllll_closed c1806tllllr_closed
theorem c1806tlllrl_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tlllrl.values = true := by
  decide +kernel
theorem c1806tlllrr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tlllrr.values = true := by
  decide +kernel
theorem c1806tlllr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tlllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2823187646896) c1806tlllrl c1806tlllrr (by decide +kernel) c1806tlllrl_closed c1806tlllrr_closed
theorem c1806tlll_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2823136135600) c1806tllll c1806tlllr (by decide +kernel) c1806tllll_closed c1806tlllr_closed
theorem c1806tllrll_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tllrll.values = true := by
  decide +kernel
theorem c1806tllrlr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tllrlr.values = true := by
  decide +kernel
theorem c1806tllrl_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tllrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1276813719984) c1806tllrll c1806tllrlr (by decide +kernel) c1806tllrll_closed c1806tllrlr_closed
theorem c1806tllrrl_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tllrrl.values = true := by
  decide +kernel
theorem c1806tllrrr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tllrrr.values = true := by
  decide +kernel
theorem c1806tllrr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tllrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1276828400048) c1806tllrrl c1806tllrrr (by decide +kernel) c1806tllrrl_closed c1806tllrrr_closed
theorem c1806tllr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1276865231280) c1806tllrl c1806tllrr (by decide +kernel) c1806tllrl_closed c1806tllrr_closed
theorem c1806tll_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2823150815664) c1806tlll c1806tllr (by decide +kernel) c1806tlll_closed c1806tllr_closed
theorem c1806tlrlll_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tlrlll.values = true := by
  decide +kernel
theorem c1806tlrllr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tlrllr.values = true := by
  decide +kernel
theorem c1806tlrll_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tlrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1414252643532) c1806tlrlll c1806tlrllr (by decide +kernel) c1806tlrlll_closed c1806tlrllr_closed
theorem c1806tlrlrl_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tlrlrl.values = true := by
  decide +kernel
theorem c1806tlrlrr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tlrlrr.values = true := by
  decide +kernel
theorem c1806tlrlr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tlrlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1414267323596) c1806tlrlrl c1806tlrlrr (by decide +kernel) c1806tlrlrl_closed c1806tlrlrr_closed
theorem c1806tlrl_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1414304154828) c1806tlrll c1806tlrlr (by decide +kernel) c1806tlrll_closed c1806tlrlr_closed
theorem c1806tlrrll_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tlrrll.values = true := by
  decide +kernel
theorem c1806tlrrlr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tlrrlr.values = true := by
  decide +kernel
theorem c1806tlrrl_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tlrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2380634076364) c1806tlrrll c1806tlrrlr (by decide +kernel) c1806tlrrll_closed c1806tlrrlr_closed
theorem c1806tlrrrl_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tlrrrl.values = true := by
  decide +kernel
theorem c1806tlrrrr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tlrrrr.values = true := by
  decide +kernel
theorem c1806tlrrr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tlrrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2380672742604) c1806tlrrrl c1806tlrrrr (by decide +kernel) c1806tlrrrl_closed c1806tlrrrr_closed
theorem c1806tlrr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2380701185228) c1806tlrrl c1806tlrrr (by decide +kernel) c1806tlrrl_closed c1806tlrrr_closed
theorem c1806tlr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1414334432460) c1806tlrl c1806tlrr (by decide +kernel) c1806tlrl_closed c1806tlrr_closed
theorem c1806tl_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1276895508912) c1806tll c1806tlr (by decide +kernel) c1806tll_closed c1806tlr_closed
theorem c1806trllll_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trllll.values = true := by
  decide +kernel
theorem c1806trlllr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trlllr.values = true := by
  decide +kernel
theorem c1806trlll_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89201915864) c1806trllll c1806trlllr (by decide +kernel) c1806trllll_closed c1806trlllr_closed
theorem c1806trllrl_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trllrl.values = true := by
  decide +kernel
theorem c1806trllrr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trllrr.values = true := by
  decide +kernel
theorem c1806trllr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2823149897253) c1806trllrl c1806trllrr (by decide +kernel) c1806trllrl_closed c1806trllrr_closed
theorem c1806trll_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2823135704613) c1806trlll c1806trllr (by decide +kernel) c1806trlll_closed c1806trllr_closed
theorem c1806trlrll_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trlrll.values = true := by
  decide +kernel
theorem c1806trlrlr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trlrlr.values = true := by
  decide +kernel
theorem c1806trlrl_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1276895479333) c1806trlrll c1806trlrlr (by decide +kernel) c1806trlrll_closed c1806trlrlr_closed
theorem c1806trlrrl_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trlrrl.values = true := by
  decide +kernel
theorem c1806trlrrr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trlrrr.values = true := by
  decide +kernel
theorem c1806trlrr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1276894590501) c1806trlrrl c1806trlrrr (by decide +kernel) c1806trlrrl_closed c1806trlrrr_closed
theorem c1806trlr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1276827481637) c1806trlrl c1806trlrr (by decide +kernel) c1806trlrl_closed c1806trlrr_closed
theorem c1806trl_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2823217006117) c1806trll c1806trlr (by decide +kernel) c1806trll_closed c1806trlr_closed
theorem c1806trrlll_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trrlll.values = true := by
  decide +kernel
theorem c1806trrllr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trrllr.values = true := by
  decide +kernel
theorem c1806trrll_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 88181492521) c1806trrlll c1806trrllr (by decide +kernel) c1806trrlll_closed c1806trrllr_closed
theorem c1806trrlrl_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trrlrl.values = true := by
  decide +kernel
theorem c1806trrlrr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trrlrr.values = true := by
  decide +kernel
theorem c1806trrlr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trrlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2736323425) c1806trrlrl c1806trrlrr (by decide +kernel) c1806trrlrl_closed c1806trrlrr_closed
theorem c1806trrl_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 88195283753) c1806trrll c1806trrlr (by decide +kernel) c1806trrll_closed c1806trrlr_closed
theorem c1806trrrll_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trrrll.values = true := by
  decide +kernel
theorem c1806trrrlr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trrrlr.values = true := by
  decide +kernel
theorem c1806trrrl_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 88181519678) c1806trrrll c1806trrrlr (by decide +kernel) c1806trrrll_closed c1806trrrlr_closed
theorem c1806trrrrl_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trrrrl.values = true := by
  decide +kernel
theorem c1806trrrrr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trrrrr.values = true := by
  decide +kernel
theorem c1806trrrr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trrrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805320851) c1806trrrrl c1806trrrrr (by decide +kernel) c1806trrrrl_closed c1806trrrrr_closed
theorem c1806trrr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2698603590) c1806trrrl c1806trrrr (by decide +kernel) c1806trrrl_closed c1806trrrr_closed
theorem c1806trr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 88181060926) c1806trrl c1806trrr (by decide +kernel) c1806trrl_closed c1806trrr_closed
theorem c1806tr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1276866147877) c1806trl c1806trr (by decide +kernel) c1806trl_closed c1806trr_closed
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89134778328) c1806tl c1806tr (by decide +kernel) c1806tl_closed c1806tr_closed
end SchneewolfMath.BusyBeaver.BB4.Part130

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part130
