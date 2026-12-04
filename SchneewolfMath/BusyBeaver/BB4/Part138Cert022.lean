import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c2028M : Machine 4 := unpackMachine4 760779277
noncomputable def c2028tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7a8e000ee940778ef36293bd401de6740004d9999d00015666674077d59984c0000000c804077800050c00000000601474800018001df36661300003333201
noncomputable def c2028tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38003793000ecccde4cef85e6cae63be0cab2b99ea3800048300019990e08003de6ccbe01df5655904ef5000038200000190e08003b2accbe
noncomputable def c2028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32159389249) c2028tl c2028tr
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x156666cc8077ab2b36559998ef3655979b00018000), (unpackWindows 5 3 5 0xef3bd4f51c0038000), c2028t⟩
theorem c2028tl_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028tl.values = true := by
  decide +kernel
theorem c2028tr_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028tr.values = true := by
  decide +kernel
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32159389249) c2028tl c2028tr (by decide +kernel) c2028tl_closed c2028tr_closed
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 709587277
noncomputable def c2029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30320ccb0c133f7cfd03330cc00c3c30f0300c1
noncomputable def c2029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cffce30cccf30f3b3ce3ccbf320038fce
noncomputable def c2029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2029tl c2029tr
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2029t⟩
theorem c2029tl_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tl.values = true := by
  decide +kernel
theorem c2029tr_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tr.values = true := by
  decide +kernel
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2029tl c2029tr (by decide +kernel) c2029tl_closed c2029tr_closed
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
noncomputable def c2030M : Machine 4 := unpackMachine4 715987277
noncomputable def c2030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332cccbcfd00cb03203070c100c3c30f030cfd
noncomputable def c2030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccfceff38c33c3383cefcc800e033b3ce
noncomputable def c2030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2030tl c2030tr
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2030t⟩
theorem c2030tl_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tl.values = true := by
  decide +kernel
theorem c2030tr_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tr.values = true := by
  decide +kernel
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2030tl c2030tr (by decide +kernel) c2030tl_closed c2030tr_closed
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 731987277
noncomputable def c2031tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32fcee9cbd0cbf34beef432fceefbbd0cbf3cbeef40078800050c000000006014748000180cbf200006032fc807bbd0
noncomputable def c2031tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcbf23dde5b32fcf29796c01f23dde5b32fcee9796c8bf2000e5b32fc800396c01f3ba5e5b007cf29796c
noncomputable def c2031tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3503873969104) c2031tllll c2031tlllr
noncomputable def c2031tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32fcd394bf001f37dd2fc32fcdf74bf001f34e52fc007c8f74bf0cbf37dde5b007cd39796ccbf34e5e5b32fc8f74bf0
noncomputable def c2031tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3e5fca5f795f97ee97de5000fca5f794003ee97de58a8e000f694f978003de57e5e000f794f97ee97de5
noncomputable def c2031tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c2031tllrl c2031tllrr
noncomputable def c2031tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33520318828) c2031tlll c2031tllr
noncomputable def c2031tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5f743827e5f4e5f794f15000038200000190e09f97df77de53e5e3ddf795f978f77de53e5f7ddf794f97d397de5
noncomputable def c2031tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8bf201ee8f80788f747aa01f201ee8f80006e9ca1e7e640001838f15007ba1e00014bee878000729ca1e
noncomputable def c2031tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 87638914) c2031tlrll c2031tlrlr
noncomputable def c2031tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8bf3cbee8fb2fceefba3e01f3cbee8f807ceefba3e01f34bee8fa2fcd2fba3ecbf34bee8fa2fceefba3e
noncomputable def c2031tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcbf3ca728f807cf29ca3e8bf3ca728fb2fcee9ca3e01e3ba728f807cee9ca3e8bf3ba728f8078f29ca3e
noncomputable def c2031tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3503874357822) c2031tlrrl c2031tlrrr
noncomputable def c2031tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3503754295870) c2031tlrl c2031tlrr
noncomputable def c2031tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2171091910117) c2031tll c2031tlr
noncomputable def c2031trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7c8f6c7ca01f3ca31f2a2fcf28c7cacbf3ca31f2a2fcee8c7ca8bf20031f2b2fc800c7ca01f3ba31f2b2fcee8c7ca
noncomputable def c2031trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3e643dd197a2fcd38c7cacbf34e31f2b2fcdf6c7cacbf23db1f2807cdf6c7ca8bf37db1f2807cd38c7ca
noncomputable def c2031trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2404258334666) c2031trlll c2031trllr
noncomputable def c2031trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf996efb65e7e6401ed978f9952fb65e7e654bed979f99539465e3e657dd1979f995f7465e3e654e51978f99007b65e
noncomputable def c2031trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c5e3dd3999f99729c65e000e3dd3999f996e9c65e3e65cbed979f9972fb65e3e65ba71978f99729c65e
noncomputable def c2031trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2171490776670) c2031trlrl c2031trlrr
noncomputable def c2031trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2171390608990) c2031trll c2031trlr
noncomputable def c2031trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f97d394e66000f4e53998f17d394e663e5f4e53998f97df74e667e5e3dd3998003df74e663c5f7dd3999f97df74e66
noncomputable def c2031trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7e5f4e532cdf97df74cb33e5f4e532cdf978f74cb3000e000e24df978000cb33e5e3dd32ccf97df74cb3
noncomputable def c2031trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2380351407235) c2031trrll c2031trrlr
noncomputable def c2031trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3e5fba732ccf97f2fbcb37e5fcbef2ccf97eefbcb37e5e01ef2ccf97d2fbcb37e5f4bef2cdf97eefbcb3
noncomputable def c2031trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfca7334c003f2fbcd3000fba7334c003d2fbcd33e5fca732cdf97f29ccb33c5e01ef34c003eefbcd3
noncomputable def c2031trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2171087735987) c2031trrrl c2031trrrr
noncomputable def c2031trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071460629683) c2031trrl c2031trrr
noncomputable def c2031tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071476330086) c2031trl c2031trr
noncomputable def c2031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1027165766) c2031tl c2031tr
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xe539ba7397deefba5f601ee9cbdf771eefca5f74bd394bee83dd00018000), (unpackWindows 11 3 5 0x197e62fc80f901e2fcbcf979e2f3c55151c0038000), c2031t⟩
theorem c2031tllll_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tllll.values = true := by
  decide +kernel
theorem c2031tlllr_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tlllr.values = true := by
  decide +kernel
theorem c2031tlll_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3503873969104) c2031tllll c2031tlllr (by decide +kernel) c2031tllll_closed c2031tlllr_closed
theorem c2031tllrl_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tllrl.values = true := by
  decide +kernel
theorem c2031tllrr_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tllrr.values = true := by
  decide +kernel
theorem c2031tllr_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c2031tllrl c2031tllrr (by decide +kernel) c2031tllrl_closed c2031tllrr_closed
theorem c2031tll_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33520318828) c2031tlll c2031tllr (by decide +kernel) c2031tlll_closed c2031tllr_closed
theorem c2031tlrll_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tlrll.values = true := by
  decide +kernel
theorem c2031tlrlr_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tlrlr.values = true := by
  decide +kernel
theorem c2031tlrl_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 87638914) c2031tlrll c2031tlrlr (by decide +kernel) c2031tlrll_closed c2031tlrlr_closed
theorem c2031tlrrl_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tlrrl.values = true := by
  decide +kernel
theorem c2031tlrrr_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tlrrr.values = true := by
  decide +kernel
theorem c2031tlrr_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3503874357822) c2031tlrrl c2031tlrrr (by decide +kernel) c2031tlrrl_closed c2031tlrrr_closed
theorem c2031tlr_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3503754295870) c2031tlrl c2031tlrr (by decide +kernel) c2031tlrl_closed c2031tlrr_closed
theorem c2031tl_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2171091910117) c2031tll c2031tlr (by decide +kernel) c2031tll_closed c2031tlr_closed
theorem c2031trlll_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031trlll.values = true := by
  decide +kernel
theorem c2031trllr_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031trllr.values = true := by
  decide +kernel
theorem c2031trll_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2404258334666) c2031trlll c2031trllr (by decide +kernel) c2031trlll_closed c2031trllr_closed
theorem c2031trlrl_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031trlrl.values = true := by
  decide +kernel
theorem c2031trlrr_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031trlrr.values = true := by
  decide +kernel
theorem c2031trlr_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2171490776670) c2031trlrl c2031trlrr (by decide +kernel) c2031trlrl_closed c2031trlrr_closed
theorem c2031trl_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2171390608990) c2031trll c2031trlr (by decide +kernel) c2031trll_closed c2031trlr_closed
theorem c2031trrll_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031trrll.values = true := by
  decide +kernel
theorem c2031trrlr_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031trrlr.values = true := by
  decide +kernel
theorem c2031trrl_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2380351407235) c2031trrll c2031trrlr (by decide +kernel) c2031trrll_closed c2031trrlr_closed
theorem c2031trrrl_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031trrrl.values = true := by
  decide +kernel
theorem c2031trrrr_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031trrrr.values = true := by
  decide +kernel
theorem c2031trrr_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2171087735987) c2031trrrl c2031trrrr (by decide +kernel) c2031trrrl_closed c2031trrrr_closed
theorem c2031trr_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071460629683) c2031trrl c2031trrr (by decide +kernel) c2031trrl_closed c2031trrr_closed
theorem c2031tr_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071476330086) c2031trl c2031trr (by decide +kernel) c2031trl_closed c2031trr_closed
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1027165766) c2031tl c2031tr (by decide +kernel) c2031tl_closed c2031tr_closed
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 744787277
noncomputable def c2032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33233f7cfdc0c80c100c3c30f0330c1
noncomputable def c2032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fff8c3333cf3fe3ccbf320ff8ffe
noncomputable def c2032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2032tl c2032tr
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2032t⟩
theorem c2032tl_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tl.values = true := by
  decide +kernel
theorem c2032tr_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tr.values = true := by
  decide +kernel
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2032tl c2032tr (by decide +kernel) c2032tl_closed c2032tr_closed
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 747987277
noncomputable def c2033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f32c0cbc320ccb0c133f7c0c00c3c300307cfd
noncomputable def c2033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfffe30cfc330ffb3fef0f8cfef3f8ffe
noncomputable def c2033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2033tl c2033tr
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2033t⟩
theorem c2033tl_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tl.values = true := by
  decide +kernel
theorem c2033tr_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tr.values = true := by
  decide +kernel
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2033tl c2033tr (by decide +kernel) c2033tl_closed c2033tr_closed
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 757587277
noncomputable def c2034tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fd0c3f730fd00304f3cc3ff300fc13c0300ff03ffc0f0f0000c0f0303cfc0f0cc
noncomputable def c2034tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff30c3cc33f3f3ffbc3fe03ffb3033f03f80f32f00fbc0320fff73ffd00cc803fe
noncomputable def c2034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c2034tl c2034tr
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0xfcc3f00), c2034t⟩
theorem c2034tl_closed : every (GhostNGram.checkLocal c2034M c2034S 2) c2034tl.values = true := by
  decide +kernel
theorem c2034tr_closed : every (GhostNGram.checkLocal c2034M c2034S 2) c2034tr.values = true := by
  decide +kernel
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 2) c2034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c2034tl c2034tr (by decide +kernel) c2034tl_closed c2034tr_closed
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
noncomputable def c2035M : Machine 4 := unpackMachine4 767187277
noncomputable def c2035tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccbc03ecc3f400c10c3f7c0320cf30f0ccfc330f00c000c0f030fc033f3cc
noncomputable def c2035tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffcffff3fcfcf33f33cfcc0ff3fc3cc30f33c3cfc3fef03f803fecc0cc33f3
noncomputable def c2035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c2035tl c2035tr
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2035t⟩
theorem c2035tl_closed : every (GhostNGram.checkLocal c2035M c2035S 2) c2035tl.values = true := by
  decide +kernel
theorem c2035tr_closed : every (GhostNGram.checkLocal c2035M c2035S 2) c2035tr.values = true := by
  decide +kernel
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 2) c2035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c2035tl c2035tr (by decide +kernel) c2035tl_closed c2035tr_closed
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 16066395277
noncomputable def c2036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33233f7cfdc0c80c100c3c30f0330c1
noncomputable def c2036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccf33ccbf3230cfcf3
noncomputable def c2036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2036tl c2036tr
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2036t⟩
theorem c2036tl_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tl.values = true := by
  decide +kernel
theorem c2036tr_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tr.values = true := by
  decide +kernel
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2036tl c2036tr (by decide +kernel) c2036tl_closed c2036tr_closed
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 18626395277
noncomputable def c2037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323ccbcfdc0c833203070c100c3c30f030cfd
noncomputable def c2037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3fff3cfc3f30cfc3333cccff
noncomputable def c2037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2037tl c2037tr
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2037t⟩
theorem c2037tl_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037tl.values = true := by
  decide +kernel
theorem c2037tr_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037tr.values = true := by
  decide +kernel
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2037tl c2037tr (by decide +kernel) c2037tl_closed c2037tr_closed
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 706251297
noncomputable def c2038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf03333cff32ccc8f3200cf0cdc3040cdf03003030c000c0304332
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2038t⟩
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038t.values = true := by
  decide +kernel
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 706259297
noncomputable def c2039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370c1003700df03000100c0c30f0c00c1
noncomputable def c2039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cff32c0ccc330ccb332f334032c0c8f32
noncomputable def c2039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2039tl c2039tr
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2039t⟩
theorem c2039tl_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tl.values = true := by
  decide +kernel
theorem c2039tr_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tr.values = true := by
  decide +kernel
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2039tl c2039tr (by decide +kernel) c2039tl_closed c2039tr_closed
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
noncomputable def c2040M : Machine 4 := unpackMachine4 709467297
noncomputable def c2040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c0cccf3fccb3323cc800ec3370c10337c0c00c0c300304332
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2040t⟩
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040t.values = true := by
  decide +kernel
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 712667297
noncomputable def c2041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3370c103370cdf03000100c0c30f0c00c1
noncomputable def c2041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cf00ec0ccc333ccbf32c0c8332ccc800e
noncomputable def c2041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2041tl c2041tr
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2041t⟩
theorem c2041tl_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tl.values = true := by
  decide +kernel
theorem c2041tr_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tr.values = true := by
  decide +kernel
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2041tl c2041tr (by decide +kernel) c2041tl_closed c2041tr_closed
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
noncomputable def c2042M : Machine 4 := unpackMachine4 715867297
noncomputable def c2042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdf0300c100c0c30f0c30c1
noncomputable def c2042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03330cccf3fcc800e0ccb3323ccb00e
noncomputable def c2042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2042tl c2042tr
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2042t⟩
theorem c2042tl_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042tl.values = true := by
  decide +kernel
theorem c2042tr_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042tr.values = true := by
  decide +kernel
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2042tl c2042tr (by decide +kernel) c2042tl_closed c2042tr_closed
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 719067297
noncomputable def c2043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf03333cc00e3ccbf3200cc33203370cd030403030c3c0cc307332
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2043t⟩
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043t.values = true := by
  decide +kernel
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 725467297
noncomputable def c2044tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc030f3033c000cf0c033000c303030c3330
noncomputable def c2044tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337cc103370cd03070c1f030f0cfc30cc1
noncomputable def c2044tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2044tll c2044tlr
noncomputable def c2044trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3800ec03830eccc8f320f373cd0ccbf32
noncomputable def c2044trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3cccf0f333cf033fc380ce00cc333
noncomputable def c2044tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2044trl c2044trr
noncomputable def c2044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2044tl c2044tr
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2044t⟩
theorem c2044tll_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044tll.values = true := by
  decide +kernel
theorem c2044tlr_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044tlr.values = true := by
  decide +kernel
theorem c2044tl_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2044tll c2044tlr (by decide +kernel) c2044tll_closed c2044tlr_closed
theorem c2044trl_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044trl.values = true := by
  decide +kernel
theorem c2044trr_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044trr.values = true := by
  decide +kernel
theorem c2044tr_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2044trl c2044trr (by decide +kernel) c2044trl_closed c2044trr_closed
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2044tl c2044tr (by decide +kernel) c2044tl_closed c2044tr_closed
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 728667297
noncomputable def c2045tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0070013007c0c00c0c30f0c0001
noncomputable def c2045tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340cdc334c0dc30400dc037c0d
noncomputable def c2045tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2045tll c2045tlr
noncomputable def c2045trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccb3323ccbc3200cb03230c8332
noncomputable def c2045trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cf033c038c0ef038c33
noncomputable def c2045tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2045trl c2045trr
noncomputable def c2045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2045tl c2045tr
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2045t⟩
theorem c2045tll_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tll.values = true := by
  decide +kernel
theorem c2045tlr_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tlr.values = true := by
  decide +kernel
theorem c2045tl_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2045tll c2045tlr (by decide +kernel) c2045tll_closed c2045tlr_closed
theorem c2045trl_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045trl.values = true := by
  decide +kernel
theorem c2045trr_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045trr.values = true := by
  decide +kernel
theorem c2045tr_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2045trl c2045trr (by decide +kernel) c2045trl_closed c2045trr_closed
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2045tl c2045tr (by decide +kernel) c2045tl_closed c2045tr_closed
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 731867297
noncomputable def c2046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032c334ccdf3340c1c307c3000c0c30f0300cd
noncomputable def c2046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3c0ccc33f0cff32003b332f0c83323ccb00e
noncomputable def c2046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2046tl c2046tr
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2046t⟩
theorem c2046tl_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046tl.values = true := by
  decide +kernel
theorem c2046tr_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046tr.values = true := by
  decide +kernel
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2046tl c2046tr (by decide +kernel) c2046tl_closed c2046tr_closed
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 735067297
noncomputable def c2047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf03333cc00e3ccbf3200cc33203370cd030403030c3c0cc307332
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2047t⟩
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047t.values = true := by
  decide +kernel
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 741467297
noncomputable def c2048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c0cccf3fccb3323cc803ec3370c10337c0c00c0c300304332
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2048t⟩
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048t.values = true := by
  decide +kernel
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 744667297
noncomputable def c2049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c10334c0100c0c30f0300c1
noncomputable def c2049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf03333cc03eccc8f32fccb03e
noncomputable def c2049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2049tl c2049tr
noncomputable def c2049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2049t⟩
theorem c2049tl_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049tl.values = true := by
  decide +kernel
theorem c2049tr_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049tr.values = true := by
  decide +kernel
theorem c2049t_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2049tl c2049tr (by decide +kernel) c2049tl_closed c2049tr_closed
noncomputable def c2049 : VerifiedNonhalting4 := ⟨c2049M,
  GhostNGram.check_neverHalts c2049M c2049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2049t_closed)⟩
noncomputable def c2050M : Machine 4 := unpackMachine4 747867297
noncomputable def c2050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdf0300c100c0c30f0c30c1
noncomputable def c2050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf033f0cccf3fcc803e0ccb3323ccb03e
noncomputable def c2050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2050tl c2050tr
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2050t⟩
theorem c2050tl_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tl.values = true := by
  decide +kernel
theorem c2050tr_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tr.values = true := by
  decide +kernel
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2050tl c2050tr (by decide +kernel) c2050tl_closed c2050tr_closed
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 751067297
noncomputable def c2051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdf0300c100c0c30f0c30c1
noncomputable def c2051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3c0ccc3333cc03eccc8f32fccb03e
noncomputable def c2051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2051tl c2051tr
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2051t⟩
theorem c2051tl_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051tl.values = true := by
  decide +kernel
theorem c2051tr_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051tr.values = true := by
  decide +kernel
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2051tl c2051tr (by decide +kernel) c2051tl_closed c2051tr_closed
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
noncomputable def c2052M : Machine 4 := unpackMachine4 760667297
noncomputable def c2052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c0cccf3fccb3323cc803ec3370c10337c0c00c0c300304332
noncomputable def c2052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2052t⟩
theorem c2052t_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052t.values = true := by
  decide +kernel
noncomputable def c2052 : VerifiedNonhalting4 := ⟨c2052M,
  GhostNGram.check_neverHalts c2052M c2052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2052t_closed)⟩
noncomputable def c2053M : Machine 4 := unpackMachine4 767067297
noncomputable def c2053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332c3040cdc337c0c00c0c3030300c1
noncomputable def c2053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cf0333ccbf3200f80f3
noncomputable def c2053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2053tl c2053tr
noncomputable def c2053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2053t⟩
theorem c2053tl_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tl.values = true := by
  decide +kernel
theorem c2053tr_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tr.values = true := by
  decide +kernel
theorem c2053t_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2053tl c2053tr (by decide +kernel) c2053tl_closed c2053tr_closed
noncomputable def c2053 : VerifiedNonhalting4 := ⟨c2053M,
  GhostNGram.check_neverHalts c2053M c2053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2053t_closed)⟩
noncomputable def c2054M : Machine 4 := unpackMachine4 1986275297
noncomputable def c2054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33cfcf3fccb3323ccb033c3370c10337c0c00c0c300304332
noncomputable def c2054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2054t⟩
theorem c2054t_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054t.values = true := by
  decide +kernel
noncomputable def c2054 : VerifiedNonhalting4 := ⟨c2054M,
  GhostNGram.check_neverHalts c2054M c2054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2054t_closed)⟩
noncomputable def c2055M : Machine 4 := unpackMachine4 4546275297
noncomputable def c2055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdf0300c100c0c30f0c30c1
noncomputable def c2055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03ccf3f3cc00ffccb0330ccb3323cc8c33
noncomputable def c2055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2055tl c2055tr
noncomputable def c2055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2055t⟩
theorem c2055tl_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tl.values = true := by
  decide +kernel
theorem c2055tr_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tr.values = true := by
  decide +kernel
theorem c2055t_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2055tl c2055tr (by decide +kernel) c2055tl_closed c2055tr_closed
noncomputable def c2055 : VerifiedNonhalting4 := ⟨c2055M,
  GhostNGram.check_neverHalts c2055M c2055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2055t_closed)⟩
noncomputable def c2056M : Machine 4 := unpackMachine4 17346275297
noncomputable def c2056tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdf0300c100c0c30f0c30c1
noncomputable def c2056tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccf3f3cc03ffccb0330ccb3323ccbc33
noncomputable def c2056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2056tl c2056tr
noncomputable def c2056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2056t⟩
theorem c2056tl_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056tl.values = true := by
  decide +kernel
theorem c2056tr_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056tr.values = true := by
  decide +kernel
theorem c2056t_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2056tl c2056tr (by decide +kernel) c2056tl_closed c2056tr_closed
noncomputable def c2056 : VerifiedNonhalting4 := ⟨c2056M,
  GhostNGram.check_neverHalts c2056M c2056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2056t_closed)⟩
noncomputable def c2057M : Machine 4 := unpackMachine4 22466275297
noncomputable def c2057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33cfcf3fccb3323ccb033c3370c10337c0c00c0c300304332
noncomputable def c2057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2057t⟩
theorem c2057t_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057t.values = true := by
  decide +kernel
noncomputable def c2057 : VerifiedNonhalting4 := ⟨c2057M,
  GhostNGram.check_neverHalts c2057M c2057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2057t_closed)⟩
noncomputable def c2058M : Machine 4 := unpackMachine4 706291297
noncomputable def c2058tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7aa346d1aa22a8d1b46a804a201d1aa1ea880746a88aa201d1aa0077d1b46a8000146d2471ea8800050c8aa200014322a4800018000000000601ea4800018001de000143007780746a8
noncomputable def c2058tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xef50003a255454000e894000000320104a346d14d000051b46c80000da34804077d1b45347aa346d14d22a8807453401de01d14d1ea8807453404a201d14d22a8d1b4534
noncomputable def c2058tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79676786344) c2058tll c2058tlr
noncomputable def c2058trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3bd4000120d515000048300000190e0a515368da450024da3691400051a43823bd4da369165150e8da4500243a36914ef50e8da45000e3a368f4003b68da3d54543a36915515368da45
noncomputable def c2058trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2515368d8d30024da3634cef5368d8d394543a3634c0090e8d8d35454da3634e51500038d33bd43a3634cef500038d3000e3a35e4c003b68d7935454000e34d5150e8d8d3
noncomputable def c2058tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538323) c2058trl c2058trr
noncomputable def c2058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2548257798693) c2058tl c2058tr
noncomputable def c2058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x28da00746d1a3a340018000), (unpackWindows 10 3 5 0x902518aa2f544077ca2a545477a80038000), c2058t⟩
theorem c2058tll_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058tll.values = true := by
  decide +kernel
theorem c2058tlr_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058tlr.values = true := by
  decide +kernel
theorem c2058tl_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79676786344) c2058tll c2058tlr (by decide +kernel) c2058tll_closed c2058tlr_closed
theorem c2058trl_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058trl.values = true := by
  decide +kernel
theorem c2058trr_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058trr.values = true := by
  decide +kernel
theorem c2058tr_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538323) c2058trl c2058trr (by decide +kernel) c2058trl_closed c2058trr_closed
theorem c2058t_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2548257798693) c2058tl c2058tr (by decide +kernel) c2058tl_closed c2058tr_closed
noncomputable def c2058 : VerifiedNonhalting4 := ⟨c2058M,
  GhostNGram.check_neverHalts c2058M c2058S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2058t_closed)⟩
noncomputable def c2059M : Machine 4 := unpackMachine4 712699297
noncomputable def c2059tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf150003c25000149e28740006278a1d00013c50804000000320100018a508040004f14a1d01e389e27400788e789d001e349e2740078800050c000000006022a4800018001e33c52740f7880039e0
noncomputable def c2059tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x7b80788bb000f8a5224c003cf148933c54000120c0038f0cd46000e3c3afa8003800389300014a10e080038e78a5d00000190e08003e293c4501f401e1cc407b8073c45000f3c4f1140006284382
noncomputable def c2059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32346965545) c2059tl c2059tr
noncomputable def c2059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x189e293c0e7800f13c5314a4f13c52601cc0018000), (unpackWindows 5 3 5 0xf701e278a80038000), c2059t⟩
theorem c2059tl_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059tl.values = true := by
  decide +kernel
theorem c2059tr_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059tr.values = true := by
  decide +kernel
theorem c2059t_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32346965545) c2059tl c2059tr (by decide +kernel) c2059tl_closed c2059tr_closed
noncomputable def c2059 : VerifiedNonhalting4 := ⟨c2059M,
  GhostNGram.check_neverHalts c2059M c2059S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2059t_closed)⟩
noncomputable def c2060M : Machine 4 := unpackMachine4 715899297
noncomputable def c2060tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0cd00cc800c1c0304c0cd0cc073301000c330303c030f301
noncomputable def c2060tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f3cc3cc3c0ecf03bc033c3038cc0e30ccbc3320303bcc0e
noncomputable def c2060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c2060tl c2060tr
noncomputable def c2060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c2060t⟩
theorem c2060tl_closed : every (GhostNGram.checkLocal c2060M c2060S 2) c2060tl.values = true := by
  decide +kernel
theorem c2060tr_closed : every (GhostNGram.checkLocal c2060M c2060S 2) c2060tr.values = true := by
  decide +kernel
theorem c2060t_closed : every (GhostNGram.checkLocal c2060M c2060S 2) c2060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c2060tl c2060tr (by decide +kernel) c2060tl_closed c2060tr_closed
noncomputable def c2060 : VerifiedNonhalting4 := ⟨c2060M,
  GhostNGram.check_neverHalts c2060M c2060S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2060t_closed)⟩
noncomputable def c2061M : Machine 4 := unpackMachine4 719099297
noncomputable def c2061tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x51e38c6380077c6318e001de01c638014780718e001de38c6380077c6388c801df88e2320077800050c00000000601ea4800018001de38e2320fa780038e0
noncomputable def c2061tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x77807862901f401c70f4000463891d000188e2474ef50003c25051f1c46380000000320101df88c6380147e2318e001df1c463800004712201
noncomputable def c2061tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 87986215136) c2061tll c2061tlr
noncomputable def c2061trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x624438200011c58e080004638b51000e38e2da40000064382000f88c70f400a6231c3d002838c70f4003c631c3d002918c70f4003c711c3d
noncomputable def c2061trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3e2387db002988e1f6c00a0e387db000f18e1f6c00a46387db000f1c49e4c07d00787b3000e3c334f8ef50000483000e000de4c0038e387db
noncomputable def c2061tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74541598) c2061trl c2061trr
noncomputable def c2061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 954407997) c2061tl c2061tr
noncomputable def c2061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xc47118e071c00788e251c47118c6311c6201c40018000), (unpackWindows 6 3 5 0x7d001401de77a80038000), c2061t⟩
theorem c2061tll_closed : every (GhostNGram.checkLocal c2061M c2061S 2) c2061tll.values = true := by
  decide +kernel
theorem c2061tlr_closed : every (GhostNGram.checkLocal c2061M c2061S 2) c2061tlr.values = true := by
  decide +kernel
theorem c2061tl_closed : every (GhostNGram.checkLocal c2061M c2061S 2) c2061tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 87986215136) c2061tll c2061tlr (by decide +kernel) c2061tll_closed c2061tlr_closed
theorem c2061trl_closed : every (GhostNGram.checkLocal c2061M c2061S 2) c2061trl.values = true := by
  decide +kernel
theorem c2061trr_closed : every (GhostNGram.checkLocal c2061M c2061S 2) c2061trr.values = true := by
  decide +kernel
theorem c2061tr_closed : every (GhostNGram.checkLocal c2061M c2061S 2) c2061tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74541598) c2061trl c2061trr (by decide +kernel) c2061trl_closed c2061trr_closed
theorem c2061t_closed : every (GhostNGram.checkLocal c2061M c2061S 2) c2061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 954407997) c2061tl c2061tr (by decide +kernel) c2061tl_closed c2061tr_closed
noncomputable def c2061 : VerifiedNonhalting4 := ⟨c2061M,
  GhostNGram.check_neverHalts c2061M c2061S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2061t_closed)⟩
noncomputable def c2062M : Machine 4 := unpackMachine4 725499297
noncomputable def c2062tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6a7ab1d3c54000f4940004f5620101e23d3e7a000000032010000f9eac7414c807a7b001e2f9ea760078800050c000000006022a480001800001a672870078ea7a9d8
noncomputable def c2062tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3e9fa8b300283d333cc0038003893000e3d33918f150000483000f3d5a24c00000643820001ab10e0800069fa651000fa7cf514003cf53d4500283d3f5940003f4c382
noncomputable def c2062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32346973737) c2062tl c2062tr
noncomputable def c2062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1a9e9f3d69fa00f53d5a7a9e9f31e9e3d300018000), (unpackWindows 5 3 5 0x1401e278a80038000), c2062t⟩
theorem c2062tl_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062tl.values = true := by
  decide +kernel
theorem c2062tr_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062tr.values = true := by
  decide +kernel
theorem c2062t_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32346973737) c2062tl c2062tr (by decide +kernel) c2062tl_closed c2062tr_closed
noncomputable def c2062 : VerifiedNonhalting4 := ⟨c2062M,
  GhostNGram.check_neverHalts c2062M c2062S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2062t_closed)⟩
noncomputable def c2063M : Machine 4 := unpackMachine4 728699297
noncomputable def c2063tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x168d2474000519691d00011a4880400032d2201000148d2474077da348c801df465a320077800050c00000000601ea4800018001df48d23200000003201
noncomputable def c2063tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3c692793000ecb49e4c0038e8cb3e3bd4000120c003800379300000190e08000524438201de01d18a4003c691a3d000ecb468f40005a44382
noncomputable def c2063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1027839375909) c2063tl c2063tr
noncomputable def c2063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1465ad1a523400e8cb4a34932d18d223a300018000), (unpackWindows 4 3 5 0x1de77a80038000), c2063t⟩
theorem c2063tl_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063tl.values = true := by
  decide +kernel
theorem c2063tr_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063tr.values = true := by
  decide +kernel
theorem c2063t_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1027839375909) c2063tl c2063tr (by decide +kernel) c2063tl_closed c2063tr_closed
noncomputable def c2063 : VerifiedNonhalting4 := ⟨c2063M,
  GhostNGram.check_neverHalts c2063M c2063S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2063t_closed)⟩
noncomputable def c2064M : Machine 4 := unpackMachine4 731899297
noncomputable def c2064tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xef50003d2501de01e98a40006a3a91d00011d488040005f522010000cbea474077b2fa8c801f23d32fc0077800050c00000000601ea4800018001dfa8ea3200000003201
noncomputable def c2064tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf7d49e4c003e99ccd33bd4000120c0038003793000f1d49e4c00033943820001a6728780000064382000f7d474f4003e997d650001a910e080038f4ce3e
noncomputable def c2064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1014308157) c2064tl c2064tr
noncomputable def c2064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xd338cbeb51d007ad32f7d4a3a95f518ea23d300018000), (unpackWindows 4 3 5 0x1de77a80038000), c2064t⟩
theorem c2064tl_closed : every (GhostNGram.checkLocal c2064M c2064S 2) c2064tl.values = true := by
  decide +kernel
theorem c2064tr_closed : every (GhostNGram.checkLocal c2064M c2064S 2) c2064tr.values = true := by
  decide +kernel
theorem c2064t_closed : every (GhostNGram.checkLocal c2064M c2064S 2) c2064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1014308157) c2064tl c2064tr (by decide +kernel) c2064tl_closed c2064tr_closed
noncomputable def c2064 : VerifiedNonhalting4 := ⟨c2064M,
  GhostNGram.check_neverHalts c2064M c2064S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2064t_closed)⟩
noncomputable def c2065M : Machine 4 := unpackMachine4 741499297
noncomputable def c2065tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5a78a1d000189e28740004f142010000000c8040003ed4201000187da874078e1f69d001e369e2740078800050c000000006022a4800018001f601e1ec0078e2789d0
noncomputable def c2065tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xefb5224c003cf14893000e3c33718f150000483000e000e24c000006438200016a10e08003cf13c4501e201e18a4003bed3c45000e3c3edb40006284382
noncomputable def c2065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036429311013) c2065tl c2065tr
noncomputable def c2065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x189e2d3c0078c3ed3c51f6a4f137da63c3c0018000), (unpackWindows 4 3 5 0x1e278a80038000), c2065t⟩
theorem c2065tl_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tl.values = true := by
  decide +kernel
theorem c2065tr_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tr.values = true := by
  decide +kernel
theorem c2065t_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036429311013) c2065tl c2065tr (by decide +kernel) c2065tl_closed c2065tr_closed
noncomputable def c2065 : VerifiedNonhalting4 := ⟨c2065M,
  GhostNGram.check_neverHalts c2065M c2065S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2065t_closed)⟩
noncomputable def c2066M : Machine 4 := unpackMachine4 744699297
noncomputable def c2066t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cc03320f0fbc0333cc0400c1000c330303c033c0cd
noncomputable def c2066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c2066t⟩
theorem c2066t_closed : every (GhostNGram.checkLocal c2066M c2066S 2) c2066t.values = true := by
  decide +kernel
noncomputable def c2066 : VerifiedNonhalting4 := ⟨c2066M,
  GhostNGram.check_neverHalts c2066M c2066S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2066t_closed)⟩
noncomputable def c2067M : Machine 4 := unpackMachine4 747899297
noncomputable def c2067tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0337f30100307f00c000c330303c030f301
noncomputable def c2067tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cfc0330c3ccfc3e3cccbf3320f0fbfc3e
noncomputable def c2067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2067tl c2067tr
noncomputable def c2067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c2067t⟩
theorem c2067tl_closed : every (GhostNGram.checkLocal c2067M c2067S 2) c2067tl.values = true := by
  decide +kernel
theorem c2067tr_closed : every (GhostNGram.checkLocal c2067M c2067S 2) c2067tr.values = true := by
  decide +kernel
theorem c2067t_closed : every (GhostNGram.checkLocal c2067M c2067S 2) c2067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2067tl c2067tr (by decide +kernel) c2067tl_closed c2067tr_closed
noncomputable def c2067 : VerifiedNonhalting4 := ⟨c2067M,
  GhostNGram.check_neverHalts c2067M c2067S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2067t_closed)⟩
noncomputable def c2068M : Machine 4 := unpackMachine4 751099297
noncomputable def c2068tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x148da4740005a3691d00011b48804000000320100016a4880400046d491d01df68da3200778e368c801df48da320077800050c00000000601ea4800018001df1b52320f9780038d8
noncomputable def c2068tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf1b49e4c07c80767b3000e000de4c0038ecccbe3bd4000120c003da9279300014910e080038e36a6500000190e08003da91b3d01de01d98a407c8071b3d000f1b46cf40005a44382
noncomputable def c2068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1027839376165) c2068tl c2068tr
noncomputable def c2068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb46d48d871b00768da91b4ad4946d1b52201c40018000), (unpackWindows 5 3 5 0xf901de77a80038000), c2068t⟩
theorem c2068tl_closed : every (GhostNGram.checkLocal c2068M c2068S 2) c2068tl.values = true := by
  decide +kernel
theorem c2068tr_closed : every (GhostNGram.checkLocal c2068M c2068S 2) c2068tr.values = true := by
  decide +kernel
theorem c2068t_closed : every (GhostNGram.checkLocal c2068M c2068S 2) c2068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1027839376165) c2068tl c2068tr (by decide +kernel) c2068tl_closed c2068tr_closed
noncomputable def c2068 : VerifiedNonhalting4 := ⟨c2068M,
  GhostNGram.check_neverHalts c2068M c2068S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2068t_closed)⟩
noncomputable def c2069M : Machine 4 := unpackMachine4 760699297
noncomputable def c2069tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x178d2474000519791d00011a4880400032f2201000148d2474077de348c801df465e320077800050c00000000601ea4800018001df48d23200000003201
noncomputable def c2069tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3c692793000ecbc9e4c0038e8cbbe3bd4000120c003800379300000190e08000524438201de01d18a4003c691a3d000ecbc68f40005e44382
noncomputable def c2069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1027839375909) c2069tl c2069tr
noncomputable def c2069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1465ef1a523400e8cbca34932f18d223a300018000), (unpackWindows 4 3 5 0x1de77a80038000), c2069t⟩
theorem c2069tl_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069tl.values = true := by
  decide +kernel
theorem c2069tr_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069tr.values = true := by
  decide +kernel
theorem c2069t_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1027839375909) c2069tl c2069tr (by decide +kernel) c2069tl_closed c2069tr_closed
noncomputable def c2069 : VerifiedNonhalting4 := ⟨c2069M,
  GhostNGram.check_neverHalts c2069M c2069S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2069t_closed)⟩
noncomputable def c2070M : Machine 4 := unpackMachine4 706307297
noncomputable def c2070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3fccb3323ccb033c3370c10337c0c00c0c300304332
noncomputable def c2070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2070t⟩
theorem c2070t_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070t.values = true := by
  decide +kernel
noncomputable def c2070 : VerifiedNonhalting4 := ⟨c2070M,
  GhostNGram.check_neverHalts c2070M c2070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2070t_closed)⟩
noncomputable def c2071M : Machine 4 := unpackMachine4 8386315297
noncomputable def c2071tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x304f00c0303033f0000c33030fc3c03ff0
noncomputable def c2071tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c0f330c3cfc0333cf340fcd00cc8f333
noncomputable def c2071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c2071tl c2071tr
noncomputable def c2071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0x3c3f00), c2071t⟩
theorem c2071tl_closed : every (GhostNGram.checkLocal c2071M c2071S 2) c2071tl.values = true := by
  decide +kernel
theorem c2071tr_closed : every (GhostNGram.checkLocal c2071M c2071S 2) c2071tr.values = true := by
  decide +kernel
theorem c2071t_closed : every (GhostNGram.checkLocal c2071M c2071S 2) c2071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c2071tl c2071tr (by decide +kernel) c2071tl_closed c2071tr_closed
noncomputable def c2071 : VerifiedNonhalting4 := ⟨c2071M,
  GhostNGram.check_neverHalts c2071M c2071S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2071t_closed)⟩
noncomputable def c2072M : Machine 4 := unpackMachine4 9666315297
noncomputable def c2072tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x469691d3bd4000e894004da318d000134b46340000000320100131a5a320ef680038d000000000601ea4800018001de0001430004c6318d0
noncomputable def c2072tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7780746ab000e38d2cfc0004634483000168d120c003800379300000190e08ef50000483000168c689400052d1a2501de01c68d400052d2483
noncomputable def c2072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73603621) c2072tl c2072tr
noncomputable def c2072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8d2c38d2968da318c6201c40018000), (unpackWindows 4 3 5 0x1de77a80038000), c2072t⟩
theorem c2072tl_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072tl.values = true := by
  decide +kernel
theorem c2072tr_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072tr.values = true := by
  decide +kernel
theorem c2072t_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73603621) c2072tl c2072tr (by decide +kernel) c2072tl_closed c2072tr_closed
noncomputable def c2072 : VerifiedNonhalting4 := ⟨c2072M,
  GhostNGram.check_neverHalts c2072M c2072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2072t_closed)⟩
noncomputable def c2073M : Machine 4 := unpackMachine4 21186315297
noncomputable def c2073tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3c54000f09400062e320100018eb4804f1780039e001e33c754d00004f1d6d00000000c804078cf1d6a800013c6e870078b71d6a801e2000143000000001808a920000600000371718001e2dc5d430078b71d534
noncomputable def c2073tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf150e78ef7002839e3bbcf1575b8ef7000e39e371c00075b8b9f01e201e1eacf1575b8edf000f8b8e24cf150000483000e000e24c0005c64382000f8eb711400000643820001d690e08003e3ad893
noncomputable def c2073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32346946621) c2073tl c2073tr
noncomputable def c2073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x278eb71d1cf1d6e1b8b8073c75b8b8c0018000), (unpackWindows 4 3 5 0x1e278a80038000), c2073t⟩
theorem c2073tl_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073tl.values = true := by
  decide +kernel
theorem c2073tr_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073tr.values = true := by
  decide +kernel
theorem c2073t_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32346946621) c2073tl c2073tr (by decide +kernel) c2073tl_closed c2073tr_closed
noncomputable def c2073 : VerifiedNonhalting4 := ⟨c2073M,
  GhostNGram.check_neverHalts c2073M c2073S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2073t_closed)⟩
noncomputable def c2074M : Machine 4 := unpackMachine4 22466315297
noncomputable def c2074tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x469791d3bd4000e894004de318d000134bc6340000000320100131a5e320ef680038d000000000601ea4800018001de0001430004c6318d0
noncomputable def c2074tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7780746ab000e38d2efc0004634483000178d120c003800379300000190e08ef50000483000178c689400052f1a2501de01c68d400052f2483
noncomputable def c2074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73603621) c2074tl c2074tr
noncomputable def c2074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8d2e38d2978de318c6201c40018000), (unpackWindows 4 3 5 0x1de77a80038000), c2074t⟩
theorem c2074tl_closed : every (GhostNGram.checkLocal c2074M c2074S 2) c2074tl.values = true := by
  decide +kernel
theorem c2074tr_closed : every (GhostNGram.checkLocal c2074M c2074S 2) c2074tr.values = true := by
  decide +kernel
theorem c2074t_closed : every (GhostNGram.checkLocal c2074M c2074S 2) c2074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73603621) c2074tl c2074tr (by decide +kernel) c2074tl_closed c2074tr_closed
noncomputable def c2074 : VerifiedNonhalting4 := ⟨c2074M,
  GhostNGram.check_neverHalts c2074M c2074S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2074t_closed)⟩
noncomputable def c2075M : Machine 4 := unpackMachine4 706331297
noncomputable def c2075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c0cccf33cc8332cccbf3203f40c1c304c0c00c0c30f0330fd
noncomputable def c2075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2075t⟩
theorem c2075t_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075t.values = true := by
  decide +kernel
noncomputable def c2075 : VerifiedNonhalting4 := ⟨c2075M,
  GhostNGram.check_neverHalts c2075M c2075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2075t_closed)⟩
noncomputable def c2076M : Machine 4 := unpackMachine4 712739297
noncomputable def c2076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd33f7c3dc304c3d03f7001f007c3000c0c30f0300c1
noncomputable def c2076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f03b033f0ccf32fcc833230cbc32ccc8c0e
noncomputable def c2076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2076tl c2076tr
noncomputable def c2076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2076t⟩
theorem c2076tl_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tl.values = true := by
  decide +kernel
theorem c2076tr_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tr.values = true := by
  decide +kernel
theorem c2076t_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2076tl c2076tr (by decide +kernel) c2076tl_closed c2076tr_closed
noncomputable def c2076 : VerifiedNonhalting4 := ⟨c2076M,
  GhostNGram.check_neverHalts c2076M c2076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2076t_closed)⟩
noncomputable def c2077M : Machine 4 := unpackMachine4 715939297
noncomputable def c2077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd30f7c3d03f7c010307c3000c0c30f0330c1
noncomputable def c2077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfc0ec0ccc333ccbf32c0c8332ccc8c0e
noncomputable def c2077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2077tl c2077tr
noncomputable def c2077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2077t⟩
theorem c2077tl_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077tl.values = true := by
  decide +kernel
theorem c2077tr_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077tr.values = true := by
  decide +kernel
theorem c2077t_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2077tl c2077tr (by decide +kernel) c2077tl_closed c2077tr_closed
noncomputable def c2077 : VerifiedNonhalting4 := ⟨c2077M,
  GhostNGram.check_neverHalts c2077M c2077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2077t_closed)⟩
noncomputable def c2078M : Machine 4 := unpackMachine4 719139297
noncomputable def c2078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc304c3d03f7c0100c0c30f0300c1
noncomputable def c2078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf03333ccc0eccc8f32fccbc0e
noncomputable def c2078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2078tl c2078tr
noncomputable def c2078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2078t⟩
theorem c2078tl_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078tl.values = true := by
  decide +kernel
theorem c2078tr_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078tr.values = true := by
  decide +kernel
theorem c2078t_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2078tl c2078tr (by decide +kernel) c2078tl_closed c2078tr_closed
noncomputable def c2078 : VerifiedNonhalting4 := ⟨c2078M,
  GhostNGram.check_neverHalts c2078M c2078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2078t_closed)⟩
noncomputable def c2079M : Machine 4 := unpackMachine4 725539297
noncomputable def c2079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d03f7c0103070c1c030c0c00c0c300033c0c
noncomputable def c2079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc033c0cccf3fcc8c0e0ccb3323ccbc0e
noncomputable def c2079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2079tl c2079tr
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2079t⟩
theorem c2079tl_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079tl.values = true := by
  decide +kernel
theorem c2079tr_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079tr.values = true := by
  decide +kernel
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2079tl c2079tr (by decide +kernel) c2079tl_closed c2079tr_closed
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 728739297
noncomputable def c2080tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0070013007c0c00c0c30f0c0001
noncomputable def c2080tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40fdc3f4c3dc30403dc0f7c3d
noncomputable def c2080tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2080tll c2080tlr
noncomputable def c2080trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccb3323ccbc3200cb03230c8332
noncomputable def c2080trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cf033c038c0ef038c33
noncomputable def c2080tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2080trl c2080trr
noncomputable def c2080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2080tl c2080tr
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2080t⟩
theorem c2080tll_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080tll.values = true := by
  decide +kernel
theorem c2080tlr_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080tlr.values = true := by
  decide +kernel
theorem c2080tl_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2080tll c2080tlr (by decide +kernel) c2080tll_closed c2080tlr_closed
theorem c2080trl_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080trl.values = true := by
  decide +kernel
theorem c2080trr_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080trr.values = true := by
  decide +kernel
theorem c2080tr_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2080trl c2080trr (by decide +kernel) c2080trl_closed c2080trr_closed
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2080tl c2080tr (by decide +kernel) c2080tl_closed c2080tr_closed
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 731939297
noncomputable def c2081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3032f3f4032c3f7c3d03f4cfdc307c010307c3000c0c30f030c3d
noncomputable def c2081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf330cfc0ec0cfc33c03bf32003b332f0c83323cc8c0e
noncomputable def c2081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2081tl c2081tr
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2081t⟩
theorem c2081tl_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tl.values = true := by
  decide +kernel
theorem c2081tr_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tr.values = true := by
  decide +kernel
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2081tl c2081tr (by decide +kernel) c2081tl_closed c2081tr_closed
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 741539297
noncomputable def c2082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f70c130f7c3df033c0100c0c30f0c00c1
noncomputable def c2082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfc3ec0cccf33ccbf32f3f4332ccc8c3e
noncomputable def c2082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2082tl c2082tr
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2082t⟩
theorem c2082tl_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tl.values = true := by
  decide +kernel
theorem c2082tr_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tr.values = true := by
  decide +kernel
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2082tl c2082tr (by decide +kernel) c2082tl_closed c2082tr_closed
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 744739297
noncomputable def c2083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc304c3d03f7c0100c0c30f0300c1
noncomputable def c2083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf03333ccc3eccc8f32fccbc3e
noncomputable def c2083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2083tl c2083tr
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2083t⟩
theorem c2083tl_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tl.values = true := by
  decide +kernel
theorem c2083tr_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tr.values = true := by
  decide +kernel
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2083tl c2083tr (by decide +kernel) c2083tl_closed c2083tr_closed
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 747939297
noncomputable def c2084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd30f7c3d03f7c010307c3000c0c30f0330c1
noncomputable def c2084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfc3ec0cfc333ccbf32f0c8332ccc8c3e
noncomputable def c2084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2084tl c2084tr
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2084t⟩
theorem c2084tl_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084tl.values = true := by
  decide +kernel
theorem c2084tr_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084tr.values = true := by
  decide +kernel
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2084tl c2084tr (by decide +kernel) c2084tl_closed c2084tr_closed
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 751139297
noncomputable def c2085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f70c130f7c3df033c0100c0c30f0c00c1
noncomputable def c2085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfc3ec0cfc333ccbf32f3f4332ccc8c3e
noncomputable def c2085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2085tl c2085tr
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2085t⟩
theorem c2085tl_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085tl.values = true := by
  decide +kernel
theorem c2085tr_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085tr.values = true := by
  decide +kernel
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2085tl c2085tr (by decide +kernel) c2085tl_closed c2085tr_closed
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 760739297
noncomputable def c2086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4c3df0f40fdf0040c100c0c30f0330c1
noncomputable def c2086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfc3ec0cccf33ccbf32f3f4332ccc8c3e
noncomputable def c2086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2086tl c2086tr
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2086t⟩
theorem c2086tl_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086tl.values = true := by
  decide +kernel
theorem c2086tr_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086tr.values = true := by
  decide +kernel
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2086tl c2086tr (by decide +kernel) c2086tl_closed c2086tr_closed
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
noncomputable def c2087M : Machine 4 := unpackMachine4 712747297
noncomputable def c2087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70c103f70fdf03300100c0c30f0c00c1
noncomputable def c2087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfc0ec0cfc333ccbf32f0c8332ccc8c0e
noncomputable def c2087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2087tl c2087tr
noncomputable def c2087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2087t⟩
theorem c2087tl_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tl.values = true := by
  decide +kernel
theorem c2087tr_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tr.values = true := by
  decide +kernel
theorem c2087t_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2087tl c2087tr (by decide +kernel) c2087tl_closed c2087tr_closed
noncomputable def c2087 : VerifiedNonhalting4 := ⟨c2087M,
  GhostNGram.check_neverHalts c2087M c2087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2087t_closed)⟩
noncomputable def c2088M : Machine 4 := unpackMachine4 715947297
noncomputable def c2088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdf0300c100c0c30f0c30c1
noncomputable def c2088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03330cccf3fcc8c0e0ccb3323ccbc0e
noncomputable def c2088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2088tl c2088tr
noncomputable def c2088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2088t⟩
theorem c2088tl_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088tl.values = true := by
  decide +kernel
theorem c2088tr_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088tr.values = true := by
  decide +kernel
theorem c2088t_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2088tl c2088tr (by decide +kernel) c2088tl_closed c2088tr_closed
noncomputable def c2088 : VerifiedNonhalting4 := ⟨c2088M,
  GhostNGram.check_neverHalts c2088M c2088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2088t_closed)⟩
noncomputable def c2089M : Machine 4 := unpackMachine4 719147297
noncomputable def c2089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c0cccf3fccb3323cc8c0ec3f70c103f7c0c00c0c300304332
noncomputable def c2089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2089t⟩
theorem c2089t_closed : every (GhostNGram.checkLocal c2089M c2089S 1) c2089t.values = true := by
  decide +kernel
noncomputable def c2089 : VerifiedNonhalting4 := ⟨c2089M,
  GhostNGram.check_neverHalts c2089M c2089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2089t_closed)⟩
noncomputable def c2090M : Machine 4 := unpackMachine4 725547297
noncomputable def c2090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f700c00c0c300033c0c
noncomputable def c2090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf03333ccc0eccc8f32fcc8033
noncomputable def c2090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2090tl c2090tr
noncomputable def c2090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2090t⟩
theorem c2090tl_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090tl.values = true := by
  decide +kernel
theorem c2090tr_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090tr.values = true := by
  decide +kernel
theorem c2090t_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2090tl c2090tr (by decide +kernel) c2090tl_closed c2090tr_closed
noncomputable def c2090 : VerifiedNonhalting4 := ⟨c2090M,
  GhostNGram.check_neverHalts c2090M c2090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2090t_closed)⟩
noncomputable def c2091M : Machine 4 := unpackMachine4 728747297
noncomputable def c2091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd33f7c3dc0f4c3d03f40c1c307c3000c0c30f03003d
noncomputable def c2091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f03b033f0ccf32fcc833230cbc32ccc8c0e
noncomputable def c2091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2091tl c2091tr
noncomputable def c2091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2091t⟩
theorem c2091tl_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091tl.values = true := by
  decide +kernel
theorem c2091tr_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091tr.values = true := by
  decide +kernel
theorem c2091t_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2091tl c2091tr (by decide +kernel) c2091tl_closed c2091tr_closed
noncomputable def c2091 : VerifiedNonhalting4 := ⟨c2091M,
  GhostNGram.check_neverHalts c2091M c2091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2091t_closed)⟩
noncomputable def c2092M : Machine 4 := unpackMachine4 731947297
noncomputable def c2092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303230cbcfdc3f4cfd00c80c1c307c3000c0c30f0300fd
noncomputable def c2092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccc33f03b033f0cc00ec038f320ccb332fcc8c0e
noncomputable def c2092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2092tl c2092tr
noncomputable def c2092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2092t⟩
theorem c2092tl_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tl.values = true := by
  decide +kernel
theorem c2092tr_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tr.values = true := by
  decide +kernel
theorem c2092t_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2092tl c2092tr (by decide +kernel) c2092tl_closed c2092tr_closed
noncomputable def c2092 : VerifiedNonhalting4 := ⟨c2092M,
  GhostNGram.check_neverHalts c2092M c2092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2092t_closed)⟩
noncomputable def c2093M : Machine 4 := unpackMachine4 741547297
noncomputable def c2093tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3040fdc3f7c0c00c0c30f0c00c1
noncomputable def c2093tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0fb03333cff320ccb3323cc8c3e
noncomputable def c2093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2093tl c2093tr
noncomputable def c2093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2093t⟩
theorem c2093tl_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093tl.values = true := by
  decide +kernel
theorem c2093tr_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093tr.values = true := by
  decide +kernel
theorem c2093t_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2093tl c2093tr (by decide +kernel) c2093tl_closed c2093tr_closed
noncomputable def c2093 : VerifiedNonhalting4 := ⟨c2093M,
  GhostNGram.check_neverHalts c2093M c2093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2093t_closed)⟩
noncomputable def c2094M : Machine 4 := unpackMachine4 744747297
noncomputable def c2094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f7c0100c0c30f0300c1
noncomputable def c2094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf03333ccc3eccc8f32fccbc3e
noncomputable def c2094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2094tl c2094tr
noncomputable def c2094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2094t⟩
theorem c2094tl_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tl.values = true := by
  decide +kernel
theorem c2094tr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tr.values = true := by
  decide +kernel
theorem c2094t_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2094tl c2094tr (by decide +kernel) c2094tl_closed c2094tr_closed
noncomputable def c2094 : VerifiedNonhalting4 := ⟨c2094M,
  GhostNGram.check_neverHalts c2094M c2094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2094t_closed)⟩
noncomputable def c2095M : Machine 4 := unpackMachine4 747947297
noncomputable def c2095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdf0300c100c0c30f0c30c1
noncomputable def c2095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf033f0cccf3fcc8c3e0ccb3323ccbc3e
noncomputable def c2095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2095tl c2095tr
noncomputable def c2095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2095t⟩
theorem c2095tl_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tl.values = true := by
  decide +kernel
theorem c2095tr_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tr.values = true := by
  decide +kernel
theorem c2095t_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2095tl c2095tr (by decide +kernel) c2095tl_closed c2095tr_closed
noncomputable def c2095 : VerifiedNonhalting4 := ⟨c2095M,
  GhostNGram.check_neverHalts c2095M c2095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2095t_closed)⟩
noncomputable def c2096M : Machine 4 := unpackMachine4 751147297
noncomputable def c2096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdf0300c100c0c30f0c30c1
noncomputable def c2096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3c0cfc3333ccc3eccc8f32fccbc3e
noncomputable def c2096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2096tl c2096tr
noncomputable def c2096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2096t⟩
theorem c2096tl_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tl.values = true := by
  decide +kernel
theorem c2096tr_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tr.values = true := by
  decide +kernel
theorem c2096t_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2096tl c2096tr (by decide +kernel) c2096tl_closed c2096tr_closed
noncomputable def c2096 : VerifiedNonhalting4 := ⟨c2096M,
  GhostNGram.check_neverHalts c2096M c2096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2096t_closed)⟩
noncomputable def c2097M : Machine 4 := unpackMachine4 760747297
noncomputable def c2097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c0cccf3fccb3323cc8c3ec3f70c103f7c0c00c0c300304332
noncomputable def c2097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2097t⟩
theorem c2097t_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097t.values = true := by
  decide +kernel
noncomputable def c2097 : VerifiedNonhalting4 := ⟨c2097M,
  GhostNGram.check_neverHalts c2097M c2097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2097t_closed)⟩
noncomputable def c2098M : Machine 4 := unpackMachine4 4546355297
noncomputable def c2098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdf0300c100c0c30f0c30c1
noncomputable def c2098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf3f3ccc0ffccb0330ccb3323cc8c33
noncomputable def c2098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2098tl c2098tr
noncomputable def c2098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2098t⟩
theorem c2098tl_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tl.values = true := by
  decide +kernel
theorem c2098tr_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tr.values = true := by
  decide +kernel
theorem c2098t_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2098tl c2098tr (by decide +kernel) c2098tl_closed c2098tr_closed
noncomputable def c2098 : VerifiedNonhalting4 := ⟨c2098M,
  GhostNGram.check_neverHalts c2098M c2098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2098t_closed)⟩
noncomputable def c2099M : Machine 4 := unpackMachine4 8386355297
noncomputable def c2099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f700c00c0c300033c0c
noncomputable def c2099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303ccf3f3cc033ccc8f32fccb033
noncomputable def c2099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2099tl c2099tr
noncomputable def c2099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2099t⟩
theorem c2099tl_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099tl.values = true := by
  decide +kernel
theorem c2099tr_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099tr.values = true := by
  decide +kernel
theorem c2099t_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2099tl c2099tr (by decide +kernel) c2099tl_closed c2099tr_closed
noncomputable def c2099 : VerifiedNonhalting4 := ⟨c2099M,
  GhostNGram.check_neverHalts c2099M c2099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2099t_closed)⟩
noncomputable def c2100M : Machine 4 := unpackMachine4 9666355297
noncomputable def c2100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc0f4c3df0f40c1c307c3000c0c30f03003d
noncomputable def c2100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff0cccf3f3cff32c0cf332f3f43323cc8c33
noncomputable def c2100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2100tl c2100tr
noncomputable def c2100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2100t⟩
theorem c2100tl_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tl.values = true := by
  decide +kernel
theorem c2100tr_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tr.values = true := by
  decide +kernel
theorem c2100t_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2100tl c2100tr (by decide +kernel) c2100tl_closed c2100tr_closed
noncomputable def c2100 : VerifiedNonhalting4 := ⟨c2100M,
  GhostNGram.check_neverHalts c2100M c2100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2100t_closed)⟩
noncomputable def c2101M : Machine 4 := unpackMachine4 17346355297
noncomputable def c2101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdf0300c100c0c30f0c30c1
noncomputable def c2101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf3f3ccc3ffccb0330ccb3323ccbc33
noncomputable def c2101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2101tl c2101tr
noncomputable def c2101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2101t⟩
theorem c2101tl_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101tl.values = true := by
  decide +kernel
theorem c2101tr_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101tr.values = true := by
  decide +kernel
theorem c2101t_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2101tl c2101tr (by decide +kernel) c2101tl_closed c2101tr_closed
noncomputable def c2101 : VerifiedNonhalting4 := ⟨c2101M,
  GhostNGram.check_neverHalts c2101M c2101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2101t_closed)⟩
noncomputable def c2102M : Machine 4 := unpackMachine4 22466355297
noncomputable def c2102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f33cfcf3fccb3323ccb033c3f70c103f7c0c00c0c300304332
noncomputable def c2102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2102t⟩
theorem c2102t_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102t.values = true := by
  decide +kernel
noncomputable def c2102 : VerifiedNonhalting4 := ⟨c2102M,
  GhostNGram.check_neverHalts c2102M c2102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2102t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
