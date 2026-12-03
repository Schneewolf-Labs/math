import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def c407M : Machine 4 := unpackMachine4 12289889487
noncomputable def c407tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x13927002622384e49db41888e042556225df2c1095428977cb042554225df2c1095628977cb000000026d0102552c009b40400109000002000000000000800b1070000020000001b421080042550025df2c
noncomputable def c407tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x139278988a2604e49c28a2898139270988a2604e49c00a2898139276d08a2604e49d0622898139270000a2604e49c26d0898139278a2622384e49d089888e139276226223800425b4213551392789b42260
noncomputable def c407tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 344314813489720) c407tlll c407tllr
noncomputable def c407tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x421084010000026d01004954b000004010004d889b424000138a26d0900000000021004010989b415840004c289b424001090000956c4e49d88a2898139278a28a2600042426d0561000134226d090
noncomputable def c407tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x954b6228976d2552e28a25db4954b0a28976d2552d06225db4954b8988976d2552d08a25db4954b0028976d2552db4225db4000089b4214d0001000026c94425509b4212d2552c00025db4954b0988976d
noncomputable def c407tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 372476743818013) c407tlrl c407tlrr
noncomputable def c407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 344315753177696) c407tll c407tlr
noncomputable def c407trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x4e48a289b9d54b1000001c0804e442289b9d0139226226e7404e40a289b9d0139188a26e7404e46d089b9d0139026226e7400138983a4710004c260e91c400134183a4710139000a26e7404e441889b9d
noncomputable def c407trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x425500000b0b00000e39c4c4c04e48a26273a0139108989ce804e46226273a00010009b250804e40026273a01391b4189ce804e44183a73a00011b421242804e40983a73a01392260e9ce804e40a26273a
noncomputable def c407trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 17179871498) c407trll c407trlr
noncomputable def c407trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x955f0028985f2557db422617c010989838e5710956289b2d0c010909838e572557c0002617c42550a26cb4310955089b2d0c01096d060e3700011838e709c000441839c2710954009b2d0c42556226cb43
noncomputable def c407trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x424d09b418871093626d0621c425562260e7f10954289839fc425542260e7f10956289839fc955f6228985f2557e28a2617c955f0a28985f2557d0622617c955f8988985f2557d08a2617c425500260e7f
noncomputable def c407trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 164235414378591) c407trrl c407trrr
noncomputable def c407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1625756435) c407trl c407trr
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 83229910129) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 29 3 6 0x228a26228908a20a28a26224188826226d08800a26d086289b6226d089b0a26c009b8a26188984226028986d060009889b4026d089839060e09839838e000080000), (unpackWindows 8 3 6 0x139042550004c954b0042552c4000100000), c407t⟩
theorem c407tlll_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tlll.values = true := by
  decide +kernel
theorem c407tllr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tllr.values = true := by
  decide +kernel
theorem c407tll_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 344314813489720) c407tlll c407tllr (by decide +kernel) c407tlll_closed c407tllr_closed
theorem c407tlrl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tlrl.values = true := by
  decide +kernel
theorem c407tlrr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tlrr.values = true := by
  decide +kernel
theorem c407tlr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 372476743818013) c407tlrl c407tlrr (by decide +kernel) c407tlrl_closed c407tlrr_closed
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 344315753177696) c407tll c407tlr (by decide +kernel) c407tll_closed c407tlr_closed
theorem c407trll_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trll.values = true := by
  decide +kernel
theorem c407trlr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trlr.values = true := by
  decide +kernel
theorem c407trl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 17179871498) c407trll c407trlr (by decide +kernel) c407trll_closed c407trlr_closed
theorem c407trrl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trrl.values = true := by
  decide +kernel
theorem c407trrr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trrr.values = true := by
  decide +kernel
theorem c407trr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 164235414378591) c407trrl c407trrr (by decide +kernel) c407trrl_closed c407trrr_closed
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1625756435) c407trl c407trr (by decide +kernel) c407trl_closed c407trr_closed
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 2) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 83229910129) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 14849889487
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x1fc004fcfc033f03cfcff3f0f0c0fc303300000000300000300303c
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfff33f003c8f0330ccfff33d000c8333d000f7c03d3ccf7c032
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 2) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 17409889487
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30100007f0013f3f00cfc0f3f3fcfc0c0f0f0c0fc303300000000300000303f03c
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfff33ffc0cff0f23c0cc333f003c80032f00c8f33df00f4333dfccf4f0f2
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 2) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 18689889487
noncomputable def c410tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc040001fc004fcfc033f03cfcff3f0f0fcfc300303c0030000000c00330003c303f0fc
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccfc333f3ccfff0f3fc0ccf0f3fc0fc00f2000cbc0323ccf7c03dfc0f4333dfccf4f033
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c410t⟩
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tl.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 2) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 21249889487
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x1fc004fcfc033f03cfcff3f0f0c0fc303300000000300000300303c
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfff33f003c8f0330ccfff33d000c8333d000f7c03d3ccf7c032
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 2) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 22529889487
noncomputable def c412tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303cfc30003c003f0000c0000003000cc000f0c0
noncomputable def c412tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc3f3f3fcfc00ff00cfc0c3f0f0fcfc3f03cfc
noncomputable def c412tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c412tlll c412tllr
noncomputable def c412tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0100007f00100c04fffcfcff00ffc0fff3fffc
noncomputable def c412tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f430fd3c3f4f33df00f7f03d0ccf7f33d
noncomputable def c412tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c412tlrl c412tlrr
noncomputable def c412tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c412tll c412tlr
noncomputable def c412trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffd3cff7f3fd03ff403fd0f3f4fcfdff3f433fd
noncomputable def c412trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cc03f203fc800f2ffff40032f00c80cf2
noncomputable def c412trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c412trll c412trlr
noncomputable def c412trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fffccfc30ff3c3fc333f3f3ccf03ffc0fcf33f
noncomputable def c412trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffcf3ff3f3fffcff0cffff3ff
noncomputable def c412trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15615) c412trrl c412trrr
noncomputable def c412tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61683) c412trl c412trr
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 5 3 2 0x3f3c3f00), c412t⟩
theorem c412tlll_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tlll.values = true := by
  decide +kernel
theorem c412tllr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tllr.values = true := by
  decide +kernel
theorem c412tll_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c412tlll c412tllr (by decide +kernel) c412tlll_closed c412tllr_closed
theorem c412tlrl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tlrl.values = true := by
  decide +kernel
theorem c412tlrr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tlrr.values = true := by
  decide +kernel
theorem c412tlr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c412tlrl c412tlrr (by decide +kernel) c412tlrl_closed c412tlrr_closed
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c412tll c412tlr (by decide +kernel) c412tll_closed c412tlr_closed
theorem c412trll_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trll.values = true := by
  decide +kernel
theorem c412trlr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trlr.values = true := by
  decide +kernel
theorem c412trl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c412trll c412trlr (by decide +kernel) c412trll_closed c412trlr_closed
theorem c412trrl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trrl.values = true := by
  decide +kernel
theorem c412trrr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trrr.values = true := by
  decide +kernel
theorem c412trr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15615) c412trrl c412trrr (by decide +kernel) c412trrl_closed c412trrr_closed
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61683) c412trl c412trr (by decide +kernel) c412trl_closed c412trr_closed
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 2) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part011
