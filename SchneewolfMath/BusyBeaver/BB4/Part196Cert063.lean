import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c5683M : Machine 4 := unpackMachine4 23787903217
noncomputable def c5683tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xec678c61f800000003281ec66fd51f83b19ea987e0ec674c61f83b19e1fa7d0ec67a7e9f43b19807a7d0000000006016748000180ec6747e9f43b198f547e0
noncomputable def c5683tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbf623d3f536fd8bf4fd4dbf63aa3f536fd8d30fd4dbf638c3f53417ed1faa4505fb87ea917ab38003d2500018c60a06fd5807aa1d05fa3d530b417ee9faa45
noncomputable def c5683tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 87130753) c5683tll c5683tlr
noncomputable def c5683trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2f4c63ad800be318eb6000001b6e78000630db9e002e000fad8000006538200018c14e0800bea98c7500014c6317400bbf54c75bf560000e0817e800058e
noncomputable def c5683trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2fd8d3189e3bf638c6278efd88f549e3bf62fd5278efd8ea989e3000e000da5c003d31869705fb4c6238817ee3188e2eace000120c003e318697
noncomputable def c5683tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 102788335842) c5683trl c5683trr
noncomputable def c5683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 111774813) c5683tl c5683tr
noncomputable def c5683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xd3f587ea8fd007ac6314c6354c3f541ea8fd3c7a7e30fa61faa3c0018000), (unpackWindows 6 3 5 0x17e8017bf637eafab38000), c5683t⟩
theorem c5683tll_closed : every (GhostNGram.checkLocal c5683M c5683S 2) c5683tll.values = true := by
  decide +kernel
theorem c5683tlr_closed : every (GhostNGram.checkLocal c5683M c5683S 2) c5683tlr.values = true := by
  decide +kernel
theorem c5683tl_closed : every (GhostNGram.checkLocal c5683M c5683S 2) c5683tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 87130753) c5683tll c5683tlr (by decide +kernel) c5683tll_closed c5683tlr_closed
theorem c5683trl_closed : every (GhostNGram.checkLocal c5683M c5683S 2) c5683trl.values = true := by
  decide +kernel
theorem c5683trr_closed : every (GhostNGram.checkLocal c5683M c5683S 2) c5683trr.values = true := by
  decide +kernel
theorem c5683tr_closed : every (GhostNGram.checkLocal c5683M c5683S 2) c5683tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 102788335842) c5683trl c5683trr (by decide +kernel) c5683trl_closed c5683trr_closed
theorem c5683t_closed : every (GhostNGram.checkLocal c5683M c5683S 2) c5683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 111774813) c5683tl c5683tr (by decide +kernel) c5683tl_closed c5683tr_closed
noncomputable def c5683 : VerifiedNonhalting4 := ⟨c5683M,
  GhostNGram.check_neverHalts c5683M c5683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5683t_closed)⟩
noncomputable def c5684M : Machine 4 := unpackMachine4 23787911217
noncomputable def c5684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f0c8cf2f3c8ccd00c3c3003c7ccd
noncomputable def c5684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0ffbc33f0fccfe0cf8f3efcfbcfe
noncomputable def c5684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c5684tl c5684tr
noncomputable def c5684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5684t⟩
theorem c5684tl_closed : every (GhostNGram.checkLocal c5684M c5684S 1) c5684tl.values = true := by
  decide +kernel
theorem c5684tr_closed : every (GhostNGram.checkLocal c5684M c5684S 1) c5684tr.values = true := by
  decide +kernel
theorem c5684t_closed : every (GhostNGram.checkLocal c5684M c5684S 1) c5684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c5684tl c5684tr (by decide +kernel) c5684tl_closed c5684tr_closed
noncomputable def c5684 : VerifiedNonhalting4 := ⟨c5684M,
  GhostNGram.check_neverHalts c5684M c5684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5684t_closed)⟩
noncomputable def c5685M : Machine 4 := unpackMachine4 23787919217
noncomputable def c5685tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfbf33efc0f803f23c0f8333e3c3cbf0cdfc0c800f1000c3f0303c337f0f2
noncomputable def c5685tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33f0c3fc333ffc0cff03f3ccfcfcfeff3f80cfe3c3fbf0fe0f3f803fe
noncomputable def c5685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c5685tl c5685tr
noncomputable def c5685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c5685t⟩
theorem c5685tl_closed : every (GhostNGram.checkLocal c5685M c5685S 2) c5685tl.values = true := by
  decide +kernel
theorem c5685tr_closed : every (GhostNGram.checkLocal c5685M c5685S 2) c5685tr.values = true := by
  decide +kernel
theorem c5685t_closed : every (GhostNGram.checkLocal c5685M c5685S 2) c5685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c5685tl c5685tr (by decide +kernel) c5685tl_closed c5685tr_closed
noncomputable def c5685 : VerifiedNonhalting4 := ⟨c5685M,
  GhostNGram.check_neverHalts c5685M c5685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5685t_closed)⟩
noncomputable def c5686M : Machine 4 := unpackMachine4 23787943217
noncomputable def c5686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff0ffbc3333f83f2f0fbcfef3f7c3d33f7c3100c3c3003c7c32
noncomputable def c5686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5686t⟩
theorem c5686t_closed : every (GhostNGram.checkLocal c5686M c5686S 1) c5686t.values = true := by
  decide +kernel
noncomputable def c5686 : VerifiedNonhalting4 := ⟨c5686M,
  GhostNGram.check_neverHalts c5686M c5686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5686t_closed)⟩
noncomputable def c5687M : Machine 4 := unpackMachine4 23787951217
noncomputable def c5687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccfff0f8cfe0ffbcfdf0c80f100c3c3033f43f2
noncomputable def c5687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5687t⟩
theorem c5687t_closed : every (GhostNGram.checkLocal c5687M c5687S 1) c5687t.values = true := by
  decide +kernel
noncomputable def c5687 : VerifiedNonhalting4 := ⟨c5687M,
  GhostNGram.check_neverHalts c5687M c5687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5687t_closed)⟩
noncomputable def c5688M : Machine 4 := unpackMachine4 23787959217
noncomputable def c5688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccff0ff8cfef3fbc330fcbcfdf0c80f100c3c3033f7c3e
noncomputable def c5688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5688t⟩
theorem c5688t_closed : every (GhostNGram.checkLocal c5688M c5688S 1) c5688t.values = true := by
  decide +kernel
noncomputable def c5688 : VerifiedNonhalting4 := ⟨c5688M,
  GhostNGram.check_neverHalts c5688M c5688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5688t_closed)⟩
noncomputable def c5689M : Machine 4 := unpackMachine4 23787983217
noncomputable def c5689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c83fd3ff7ffd0fc4cfd00c3c3003c7cfd
noncomputable def c5689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffffffbc3333fc3fef0f8cfef3f8ffe
noncomputable def c5689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5689tl c5689tr
noncomputable def c5689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5689t⟩
theorem c5689tl_closed : every (GhostNGram.checkLocal c5689M c5689S 1) c5689tl.values = true := by
  decide +kernel
theorem c5689tr_closed : every (GhostNGram.checkLocal c5689M c5689S 1) c5689tr.values = true := by
  decide +kernel
theorem c5689t_closed : every (GhostNGram.checkLocal c5689M c5689S 1) c5689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5689tl c5689tr (by decide +kernel) c5689tl_closed c5689tr_closed
noncomputable def c5689 : VerifiedNonhalting4 := ⟨c5689M,
  GhostNGram.check_neverHalts c5689M c5689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5689t_closed)⟩
noncomputable def c5690M : Machine 4 := unpackMachine4 23787991217
noncomputable def c5690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfffffbc330ff8cfef3f8ffe0fcbcfdf0c80f100c3c3033f7c3e
noncomputable def c5690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5690t⟩
theorem c5690t_closed : every (GhostNGram.checkLocal c5690M c5690S 1) c5690t.values = true := by
  decide +kernel
noncomputable def c5690 : VerifiedNonhalting4 := ⟨c5690M,
  GhostNGram.check_neverHalts c5690M c5690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5690t_closed)⟩
noncomputable def c5691M : Machine 4 := unpackMachine4 23787999217
noncomputable def c5691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef0c83f2f0f8cfd00c3c3003c7cfd
noncomputable def c5691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffc330ff8ffefff8cff
noncomputable def c5691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c5691tl c5691tr
noncomputable def c5691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5691t⟩
theorem c5691tl_closed : every (GhostNGram.checkLocal c5691M c5691S 1) c5691tl.values = true := by
  decide +kernel
theorem c5691tr_closed : every (GhostNGram.checkLocal c5691M c5691S 1) c5691tr.values = true := by
  decide +kernel
theorem c5691t_closed : every (GhostNGram.checkLocal c5691M c5691S 1) c5691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c5691tl c5691tr (by decide +kernel) c5691tl_closed c5691tr_closed
noncomputable def c5691 : VerifiedNonhalting4 := ⟨c5691M,
  GhostNGram.check_neverHalts c5691M c5691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5691t_closed)⟩
noncomputable def c5692M : Machine 4 := unpackMachine4 23851847217
noncomputable def c5692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333fccfef3f83fef0c83f200c3c3103c7c3e
noncomputable def c5692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5692t⟩
theorem c5692t_closed : every (GhostNGram.checkLocal c5692M c5692S 1) c5692t.values = true := by
  decide +kernel
noncomputable def c5692 : VerifiedNonhalting4 := ⟨c5692M,
  GhostNGram.check_neverHalts c5692M c5692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5692t_closed)⟩
noncomputable def c5693M : Machine 4 := unpackMachine4 24107847337
noncomputable def c5693tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330f0cfc33c0c00c000c303030c
noncomputable def c5693tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcbcf20fcbc323f33fcc03c7f32
noncomputable def c5693tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c5693tll c5693tlr
noncomputable def c5693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3fffcfc3f33fff33fffbc330ffbf3e33fbcfe3ffbcf3
noncomputable def c5693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c5693tl c5693tr
noncomputable def c5693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5693t⟩
theorem c5693tll_closed : every (GhostNGram.checkLocal c5693M c5693S 1) c5693tll.values = true := by
  decide +kernel
theorem c5693tlr_closed : every (GhostNGram.checkLocal c5693M c5693S 1) c5693tlr.values = true := by
  decide +kernel
theorem c5693tl_closed : every (GhostNGram.checkLocal c5693M c5693S 1) c5693tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c5693tll c5693tlr (by decide +kernel) c5693tll_closed c5693tlr_closed
theorem c5693tr_closed : every (GhostNGram.checkLocal c5693M c5693S 1) c5693tr.values = true := by
  decide +kernel
theorem c5693t_closed : every (GhostNGram.checkLocal c5693M c5693S 1) c5693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c5693tl c5693tr (by decide +kernel) c5693tl_closed c5693tr_closed
noncomputable def c5693 : VerifiedNonhalting4 := ⟨c5693M,
  GhostNGram.check_neverHalts c5693M c5693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5693t_closed)⟩
noncomputable def c5694M : Machine 4 := unpackMachine4 24107847397
noncomputable def c5694tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc80f1f0c8fcc00c0cccf333fcc
noncomputable def c5694tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcf8c3ef3c83f2ffcbc3e
noncomputable def c5694tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c5694tll c5694tlr
noncomputable def c5694trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfffef3f83fe3ffbc33
noncomputable def c5694trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c5694tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c5694trl c5694trr
noncomputable def c5694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c5694tl c5694tr
noncomputable def c5694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5694t⟩
theorem c5694tll_closed : every (GhostNGram.checkLocal c5694M c5694S 1) c5694tll.values = true := by
  decide +kernel
theorem c5694tlr_closed : every (GhostNGram.checkLocal c5694M c5694S 1) c5694tlr.values = true := by
  decide +kernel
theorem c5694tl_closed : every (GhostNGram.checkLocal c5694M c5694S 1) c5694tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c5694tll c5694tlr (by decide +kernel) c5694tll_closed c5694tlr_closed
theorem c5694trl_closed : every (GhostNGram.checkLocal c5694M c5694S 1) c5694trl.values = true := by
  decide +kernel
theorem c5694trr_closed : every (GhostNGram.checkLocal c5694M c5694S 1) c5694trr.values = true := by
  decide +kernel
theorem c5694tr_closed : every (GhostNGram.checkLocal c5694M c5694S 1) c5694tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c5694trl c5694trr (by decide +kernel) c5694trl_closed c5694trr_closed
theorem c5694t_closed : every (GhostNGram.checkLocal c5694M c5694S 1) c5694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c5694tl c5694tr (by decide +kernel) c5694tl_closed c5694tr_closed
noncomputable def c5694 : VerifiedNonhalting4 := ⟨c5694M,
  GhostNGram.check_neverHalts c5694M c5694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5694t_closed)⟩
noncomputable def c5695M : Machine 4 := unpackMachine4 24107847537
noncomputable def c5695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c5695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffffffbc3333fc3fef0f8cfef3f8ffe
noncomputable def c5695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5695tl c5695tr
noncomputable def c5695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5695t⟩
theorem c5695tl_closed : every (GhostNGram.checkLocal c5695M c5695S 1) c5695tl.values = true := by
  decide +kernel
theorem c5695tr_closed : every (GhostNGram.checkLocal c5695M c5695S 1) c5695tr.values = true := by
  decide +kernel
theorem c5695t_closed : every (GhostNGram.checkLocal c5695M c5695S 1) c5695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5695tl c5695tr (by decide +kernel) c5695tl_closed c5695tr_closed
noncomputable def c5695 : VerifiedNonhalting4 := ⟨c5695M,
  GhostNGram.check_neverHalts c5695M c5695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5695t_closed)⟩
noncomputable def c5696M : Machine 4 := unpackMachine4 24107847597
noncomputable def c5696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f83f2f0f80f100c0cfcf3f3c32
noncomputable def c5696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffc330ff8ffefff8cff
noncomputable def c5696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c5696tl c5696tr
noncomputable def c5696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5696t⟩
theorem c5696tl_closed : every (GhostNGram.checkLocal c5696M c5696S 1) c5696tl.values = true := by
  decide +kernel
theorem c5696tr_closed : every (GhostNGram.checkLocal c5696M c5696S 1) c5696tr.values = true := by
  decide +kernel
theorem c5696t_closed : every (GhostNGram.checkLocal c5696M c5696S 1) c5696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c5696tl c5696tr (by decide +kernel) c5696tl_closed c5696tr_closed
noncomputable def c5696 : VerifiedNonhalting4 := ⟨c5696M,
  GhostNGram.check_neverHalts c5696M c5696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5696t_closed)⟩
noncomputable def c5697M : Machine 4 := unpackMachine4 23807047297
noncomputable def c5697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff8ff233f83fe03c4cf200c0ccc3f303f2
noncomputable def c5697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffc0ffc3fc3ffcff
noncomputable def c5697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c5697tl c5697tr
noncomputable def c5697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5697t⟩
theorem c5697tl_closed : every (GhostNGram.checkLocal c5697M c5697S 1) c5697tl.values = true := by
  decide +kernel
theorem c5697tr_closed : every (GhostNGram.checkLocal c5697M c5697S 1) c5697tr.values = true := by
  decide +kernel
theorem c5697t_closed : every (GhostNGram.checkLocal c5697M c5697S 1) c5697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c5697tl c5697tr (by decide +kernel) c5697tl_closed c5697tr_closed
noncomputable def c5697 : VerifiedNonhalting4 := ⟨c5697M,
  GhostNGram.check_neverHalts c5697M c5697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5697t_closed)⟩
noncomputable def c5698M : Machine 4 := unpackMachine4 23807047477
noncomputable def c5698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ffbffe0fcc3f2f0f8ffc00c0cfc03c7cfe
noncomputable def c5698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5698t⟩
theorem c5698t_closed : every (GhostNGram.checkLocal c5698M c5698S 1) c5698t.values = true := by
  decide +kernel
noncomputable def c5698 : VerifiedNonhalting4 := ⟨c5698M,
  GhostNGram.check_neverHalts c5698M c5698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5698t_closed)⟩
noncomputable def c5699M : Machine 4 := unpackMachine4 23807047497
noncomputable def c5699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff0ff83f233f8ffc00c0cfc03c4ffe
noncomputable def c5699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5699t⟩
theorem c5699t_closed : every (GhostNGram.checkLocal c5699M c5699S 1) c5699t.values = true := by
  decide +kernel
noncomputable def c5699 : VerifiedNonhalting4 := ⟨c5699M,
  GhostNGram.check_neverHalts c5699M c5699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5699t_closed)⟩
noncomputable def c5700M : Machine 4 := unpackMachine4 24405447277
noncomputable def c5700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0f0c0ce0f38cff00380f10fc80cc00c03300f3030e
noncomputable def c5700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c5700t⟩
theorem c5700t_closed : every (GhostNGram.checkLocal c5700M c5700S 1) c5700t.values = true := by
  decide +kernel
noncomputable def c5700 : VerifiedNonhalting4 := ⟨c5700M,
  GhostNGram.check_neverHalts c5700M c5700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5700t_closed)⟩
noncomputable def c5701M : Machine 4 := unpackMachine4 24408647277
noncomputable def c5701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe03c40f20fc803100c00cc0f30331
noncomputable def c5701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcc3f03383ce0f0cf3f
noncomputable def c5701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c5701tl c5701tr
noncomputable def c5701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c5701t⟩
theorem c5701tl_closed : every (GhostNGram.checkLocal c5701M c5701S 1) c5701tl.values = true := by
  decide +kernel
theorem c5701tr_closed : every (GhostNGram.checkLocal c5701M c5701S 1) c5701tr.values = true := by
  decide +kernel
theorem c5701t_closed : every (GhostNGram.checkLocal c5701M c5701S 1) c5701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c5701tl c5701tr (by decide +kernel) c5701tl_closed c5701tr_closed
noncomputable def c5701 : VerifiedNonhalting4 := ⟨c5701M,
  GhostNGram.check_neverHalts c5701M c5701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5701t_closed)⟩
noncomputable def c5702M : Machine 4 := unpackMachine4 24437447277
noncomputable def c5702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0ff803e03f83c30fc43cc03c43f000c00f003303f2
noncomputable def c5702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5702t⟩
theorem c5702t_closed : every (GhostNGram.checkLocal c5702M c5702S 1) c5702t.values = true := by
  decide +kernel
noncomputable def c5702 : VerifiedNonhalting4 := ⟨c5702M,
  GhostNGram.check_neverHalts c5702M c5702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5702t_closed)⟩
noncomputable def c5703M : Machine 4 := unpackMachine4 24440647277
noncomputable def c5703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc3c303f83fe33fc3f10fc83cc00c00cc03c403e
noncomputable def c5703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5703t⟩
theorem c5703t_closed : every (GhostNGram.checkLocal c5703M c5703S 1) c5703t.values = true := by
  decide +kernel
noncomputable def c5703 : VerifiedNonhalting4 := ⟨c5703M,
  GhostNGram.check_neverHalts c5703M c5703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5703t_closed)⟩
noncomputable def c5704M : Machine 4 := unpackMachine4 24405447377
noncomputable def c5704tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3330cc030c0cf0330f0cfc033000c3030ccc000c
noncomputable def c5704tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff100c8cf1f3c4ff10f333ccfc300ccc3300f1
noncomputable def c5704tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c5704tll c5704tlr
noncomputable def c5704trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfceff38c0ef0383cefcc83f2f0c83323cc800e
noncomputable def c5704trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcfc3ff0ccff330fcc3f00cf03fc0c3c3
noncomputable def c5704tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c5704trl c5704trr
noncomputable def c5704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c5704tl c5704tr
noncomputable def c5704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5704t⟩
theorem c5704tll_closed : every (GhostNGram.checkLocal c5704M c5704S 1) c5704tll.values = true := by
  decide +kernel
theorem c5704tlr_closed : every (GhostNGram.checkLocal c5704M c5704S 1) c5704tlr.values = true := by
  decide +kernel
theorem c5704tl_closed : every (GhostNGram.checkLocal c5704M c5704S 1) c5704tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c5704tll c5704tlr (by decide +kernel) c5704tll_closed c5704tlr_closed
theorem c5704trl_closed : every (GhostNGram.checkLocal c5704M c5704S 1) c5704trl.values = true := by
  decide +kernel
theorem c5704trr_closed : every (GhostNGram.checkLocal c5704M c5704S 1) c5704trr.values = true := by
  decide +kernel
theorem c5704tr_closed : every (GhostNGram.checkLocal c5704M c5704S 1) c5704tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c5704trl c5704trr (by decide +kernel) c5704trl_closed c5704trr_closed
theorem c5704t_closed : every (GhostNGram.checkLocal c5704M c5704S 1) c5704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c5704tl c5704tr (by decide +kernel) c5704tl_closed c5704tr_closed
noncomputable def c5704 : VerifiedNonhalting4 := ⟨c5704M,
  GhostNGram.check_neverHalts c5704M c5704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5704t_closed)⟩
noncomputable def c5705M : Machine 4 := unpackMachine4 24437447377
noncomputable def c5705tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3333f0c03330c03c30f000c3030ccc03f0
noncomputable def c5705tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc4cf1f3c43f13f33fccf3303cccf300f1
noncomputable def c5705tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c5705tll c5705tlr
noncomputable def c5705trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe3ff833e3cfbf3e3ccbf3230cbc320cc83f2
noncomputable def c5705trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffffc333fc3fff30c3c3f00ff03330cfc3
noncomputable def c5705tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c5705trl c5705trr
noncomputable def c5705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c5705tl c5705tr
noncomputable def c5705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5705t⟩
theorem c5705tll_closed : every (GhostNGram.checkLocal c5705M c5705S 1) c5705tll.values = true := by
  decide +kernel
theorem c5705tlr_closed : every (GhostNGram.checkLocal c5705M c5705S 1) c5705tlr.values = true := by
  decide +kernel
theorem c5705tl_closed : every (GhostNGram.checkLocal c5705M c5705S 1) c5705tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c5705tll c5705tlr (by decide +kernel) c5705tll_closed c5705tlr_closed
theorem c5705trl_closed : every (GhostNGram.checkLocal c5705M c5705S 1) c5705trl.values = true := by
  decide +kernel
theorem c5705trr_closed : every (GhostNGram.checkLocal c5705M c5705S 1) c5705trr.values = true := by
  decide +kernel
theorem c5705tr_closed : every (GhostNGram.checkLocal c5705M c5705S 1) c5705tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c5705trl c5705trr (by decide +kernel) c5705trl_closed c5705trr_closed
theorem c5705t_closed : every (GhostNGram.checkLocal c5705M c5705S 1) c5705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c5705tl c5705tr (by decide +kernel) c5705tl_closed c5705tr_closed
noncomputable def c5705 : VerifiedNonhalting4 := ⟨c5705M,
  GhostNGram.check_neverHalts c5705M c5705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5705t_closed)⟩
noncomputable def c5706M : Machine 4 := unpackMachine4 24386295437
noncomputable def c5706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfcfcf00fc0cf0c3cf0f0f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c5706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0f0ffcd0fc8cff0f34ccdf337ffc0ff0ffc03c4fcd
noncomputable def c5706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c5706tl c5706tr
noncomputable def c5706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5706t⟩
theorem c5706tl_closed : every (GhostNGram.checkLocal c5706M c5706S 1) c5706tl.values = true := by
  decide +kernel
theorem c5706tr_closed : every (GhostNGram.checkLocal c5706M c5706S 1) c5706tr.values = true := by
  decide +kernel
theorem c5706t_closed : every (GhostNGram.checkLocal c5706M c5706S 1) c5706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c5706tl c5706tr (by decide +kernel) c5706tl_closed c5706tr_closed
noncomputable def c5706 : VerifiedNonhalting4 := ⟨c5706M,
  GhostNGram.check_neverHalts c5706M c5706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5706t_closed)⟩
noncomputable def c5707M : Machine 4 := unpackMachine4 24386303437
noncomputable def c5707tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c5707tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3403103c4ffc33f3cfc0ff3ffc
noncomputable def c5707tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c5707tll c5707tlr
noncomputable def c5707trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff37ccd3f37f0df03430d3c34ccd
noncomputable def c5707trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcf3f0fc83c330fc0ff
noncomputable def c5707tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c5707trl c5707trr
noncomputable def c5707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c5707tl c5707tr
noncomputable def c5707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5707t⟩
theorem c5707tll_closed : every (GhostNGram.checkLocal c5707M c5707S 1) c5707tll.values = true := by
  decide +kernel
theorem c5707tlr_closed : every (GhostNGram.checkLocal c5707M c5707S 1) c5707tlr.values = true := by
  decide +kernel
theorem c5707tl_closed : every (GhostNGram.checkLocal c5707M c5707S 1) c5707tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c5707tll c5707tlr (by decide +kernel) c5707tll_closed c5707tlr_closed
theorem c5707trl_closed : every (GhostNGram.checkLocal c5707M c5707S 1) c5707trl.values = true := by
  decide +kernel
theorem c5707trr_closed : every (GhostNGram.checkLocal c5707M c5707S 1) c5707trr.values = true := by
  decide +kernel
theorem c5707tr_closed : every (GhostNGram.checkLocal c5707M c5707S 1) c5707tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c5707trl c5707trr (by decide +kernel) c5707trl_closed c5707trr_closed
theorem c5707t_closed : every (GhostNGram.checkLocal c5707M c5707S 1) c5707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c5707tl c5707tr (by decide +kernel) c5707tl_closed c5707tr_closed
noncomputable def c5707 : VerifiedNonhalting4 := ⟨c5707M,
  GhostNGram.check_neverHalts c5707M c5707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5707t_closed)⟩
noncomputable def c5708M : Machine 4 := unpackMachine4 24386319437
noncomputable def c5708tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0cf0f3c03f03cc3f3000c0c30f0c00f0
noncomputable def c5708tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c5708tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c5708tll c5708tlr
noncomputable def c5708trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcdff343f23337ccd03c43f103343cd
noncomputable def c5708trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff0f0c33f3cfccff
noncomputable def c5708tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c5708trl c5708trr
noncomputable def c5708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c5708tl c5708tr
noncomputable def c5708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5708t⟩
theorem c5708tll_closed : every (GhostNGram.checkLocal c5708M c5708S 1) c5708tll.values = true := by
  decide +kernel
theorem c5708tlr_closed : every (GhostNGram.checkLocal c5708M c5708S 1) c5708tlr.values = true := by
  decide +kernel
theorem c5708tl_closed : every (GhostNGram.checkLocal c5708M c5708S 1) c5708tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c5708tll c5708tlr (by decide +kernel) c5708tll_closed c5708tlr_closed
theorem c5708trl_closed : every (GhostNGram.checkLocal c5708M c5708S 1) c5708trl.values = true := by
  decide +kernel
theorem c5708trr_closed : every (GhostNGram.checkLocal c5708M c5708S 1) c5708trr.values = true := by
  decide +kernel
theorem c5708tr_closed : every (GhostNGram.checkLocal c5708M c5708S 1) c5708tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c5708trl c5708trr (by decide +kernel) c5708trl_closed c5708trr_closed
theorem c5708t_closed : every (GhostNGram.checkLocal c5708M c5708S 1) c5708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c5708tl c5708tr (by decide +kernel) c5708tl_closed c5708tr_closed
noncomputable def c5708 : VerifiedNonhalting4 := ⟨c5708M,
  GhostNGram.check_neverHalts c5708M c5708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5708t_closed)⟩
noncomputable def c5709M : Machine 4 := unpackMachine4 24386375437
noncomputable def c5709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c5709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f203c4cfdf3f43c3
noncomputable def c5709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c5709tl c5709tr
noncomputable def c5709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5709t⟩
theorem c5709tl_closed : every (GhostNGram.checkLocal c5709M c5709S 1) c5709tl.values = true := by
  decide +kernel
theorem c5709tr_closed : every (GhostNGram.checkLocal c5709M c5709S 1) c5709tr.values = true := by
  decide +kernel
theorem c5709t_closed : every (GhostNGram.checkLocal c5709M c5709S 1) c5709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c5709tl c5709tr (by decide +kernel) c5709tl_closed c5709tr_closed
noncomputable def c5709 : VerifiedNonhalting4 := ⟨c5709M,
  GhostNGram.check_neverHalts c5709M c5709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5709t_closed)⟩
noncomputable def c5710M : Machine 4 := unpackMachine4 24386383437
noncomputable def c5710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c5710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3c333fc3ff3ff7ffd33f7cfd0ff43f2
noncomputable def c5710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c5710tl c5710tr
noncomputable def c5710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5710t⟩
theorem c5710tl_closed : every (GhostNGram.checkLocal c5710M c5710S 1) c5710tl.values = true := by
  decide +kernel
theorem c5710tr_closed : every (GhostNGram.checkLocal c5710M c5710S 1) c5710tr.values = true := by
  decide +kernel
theorem c5710t_closed : every (GhostNGram.checkLocal c5710M c5710S 1) c5710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c5710tl c5710tr (by decide +kernel) c5710tl_closed c5710tr_closed
noncomputable def c5710 : VerifiedNonhalting4 := ⟨c5710M,
  GhostNGram.check_neverHalts c5710M c5710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5710t_closed)⟩
noncomputable def c5711M : Machine 4 := unpackMachine4 24386263457
noncomputable def c5711tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c43fc00c00fcc3f33fc
noncomputable def c5711tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf370cdc034c0d0334ccd
noncomputable def c5711tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c5711tll c5711tlr
noncomputable def c5711trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0f0f3c33f0f3f2c3c8cf20fc8ff2
noncomputable def c5711trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c5711tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c5711trl c5711trr
noncomputable def c5711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c5711tl c5711tr
noncomputable def c5711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c5711t⟩
theorem c5711tll_closed : every (GhostNGram.checkLocal c5711M c5711S 1) c5711tll.values = true := by
  decide +kernel
theorem c5711tlr_closed : every (GhostNGram.checkLocal c5711M c5711S 1) c5711tlr.values = true := by
  decide +kernel
theorem c5711tl_closed : every (GhostNGram.checkLocal c5711M c5711S 1) c5711tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c5711tll c5711tlr (by decide +kernel) c5711tll_closed c5711tlr_closed
theorem c5711trl_closed : every (GhostNGram.checkLocal c5711M c5711S 1) c5711trl.values = true := by
  decide +kernel
theorem c5711trr_closed : every (GhostNGram.checkLocal c5711M c5711S 1) c5711trr.values = true := by
  decide +kernel
theorem c5711tr_closed : every (GhostNGram.checkLocal c5711M c5711S 1) c5711tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c5711trl c5711trr (by decide +kernel) c5711trl_closed c5711trr_closed
theorem c5711t_closed : every (GhostNGram.checkLocal c5711M c5711S 1) c5711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c5711tl c5711tr (by decide +kernel) c5711tl_closed c5711tr_closed
noncomputable def c5711 : VerifiedNonhalting4 := ⟨c5711M,
  GhostNGram.check_neverHalts c5711M c5711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5711t_closed)⟩
noncomputable def c5712M : Machine 4 := unpackMachine4 24386303457
noncomputable def c5712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334c0d0c34f0d00c40f100c00fc0ff000d
noncomputable def c5712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcc3f03c83f20f0cf3f
noncomputable def c5712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5712tl c5712tr
noncomputable def c5712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c5712t⟩
theorem c5712tl_closed : every (GhostNGram.checkLocal c5712M c5712S 1) c5712tl.values = true := by
  decide +kernel
theorem c5712tr_closed : every (GhostNGram.checkLocal c5712M c5712S 1) c5712tr.values = true := by
  decide +kernel
theorem c5712t_closed : every (GhostNGram.checkLocal c5712M c5712S 1) c5712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5712tl c5712tr (by decide +kernel) c5712tl_closed c5712tr_closed
noncomputable def c5712 : VerifiedNonhalting4 := ⟨c5712M,
  GhostNGram.check_neverHalts c5712M c5712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5712t_closed)⟩
noncomputable def c5713M : Machine 4 := unpackMachine4 24386359457
noncomputable def c5713t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff03f0cf03f0c3fc30fd000c003fc003c403f2
noncomputable def c5713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c5713t⟩
theorem c5713t_closed : every (GhostNGram.checkLocal c5713M c5713S 2) c5713t.values = true := by
  decide +kernel
noncomputable def c5713 : VerifiedNonhalting4 := ⟨c5713M,
  GhostNGram.check_neverHalts c5713M c5713S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5713t_closed)⟩
noncomputable def c5714M : Machine 4 := unpackMachine4 24386375457
noncomputable def c5714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0fc83c333fcc3d33f43fc00c00fc03c4ffd
noncomputable def c5714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5714t⟩
theorem c5714t_closed : every (GhostNGram.checkLocal c5714M c5714S 1) c5714t.values = true := by
  decide +kernel
noncomputable def c5714 : VerifiedNonhalting4 := ⟨c5714M,
  GhostNGram.check_neverHalts c5714M c5714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5714t_closed)⟩
noncomputable def c5715M : Machine 4 := unpackMachine4 24386383457
noncomputable def c5715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0fc83fd3ff43c303f43f130f43fc00c00fc03c4cfd
noncomputable def c5715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5715t⟩
theorem c5715t_closed : every (GhostNGram.checkLocal c5715M c5715S 1) c5715t.values = true := by
  decide +kernel
noncomputable def c5715 : VerifiedNonhalting4 := ⟨c5715M,
  GhostNGram.check_neverHalts c5715M c5715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5715t_closed)⟩
noncomputable def c5716M : Machine 4 := unpackMachine4 24386399457
noncomputable def c5716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0fc83c333fcc3d33f43fc00c00fc03c4ffd
noncomputable def c5716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5716t⟩
theorem c5716t_closed : every (GhostNGram.checkLocal c5716M c5716S 1) c5716t.values = true := by
  decide +kernel
noncomputable def c5716 : VerifiedNonhalting4 := ⟨c5716M,
  GhostNGram.check_neverHalts c5716M c5716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5716t_closed)⟩
noncomputable def c5717M : Machine 4 := unpackMachine4 24405447477
noncomputable def c5717t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff00ffc30ce03f0cf03f003c430f2000c0033c00ff003f2
noncomputable def c5717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c5717t⟩
theorem c5717t_closed : every (GhostNGram.checkLocal c5717M c5717S 2) c5717t.values = true := by
  decide +kernel
noncomputable def c5717 : VerifiedNonhalting4 := ⟨c5717M,
  GhostNGram.check_neverHalts c5717M c5717S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5717t_closed)⟩
noncomputable def c5718M : Machine 4 := unpackMachine4 24437447477
noncomputable def c5718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff3ff83c333fc3f230f83fc00c00fc03c4cfe
noncomputable def c5718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5718t⟩
theorem c5718t_closed : every (GhostNGram.checkLocal c5718M c5718S 1) c5718t.values = true := by
  decide +kernel
noncomputable def c5718 : VerifiedNonhalting4 := ⟨c5718M,
  GhostNGram.check_neverHalts c5718M c5718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5718t_closed)⟩
noncomputable def c5719M : Machine 4 := unpackMachine4 24386247497
noncomputable def c5719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcc3f03fccff03c43f200c00fc0ff03c3
noncomputable def c5719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5719t⟩
theorem c5719t_closed : every (GhostNGram.checkLocal c5719M c5719S 1) c5719t.values = true := by
  decide +kernel
noncomputable def c5719 : VerifiedNonhalting4 := ⟨c5719M,
  GhostNGram.check_neverHalts c5719M c5719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5719t_closed)⟩
noncomputable def c5720M : Machine 4 := unpackMachine4 24450255377
noncomputable def c5720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccb0320ccb3cdc3343cd00cb00d03c70f10f3003000300ccc0c40cd
noncomputable def c5720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ffc3f33fc3ffcf0ccc30f0cff20fcb3f2300cfc3
noncomputable def c5720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c5720tl c5720tr
noncomputable def c5720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c5720t⟩
theorem c5720tl_closed : every (GhostNGram.checkLocal c5720M c5720S 1) c5720tl.values = true := by
  decide +kernel
theorem c5720tr_closed : every (GhostNGram.checkLocal c5720M c5720S 1) c5720tr.values = true := by
  decide +kernel
theorem c5720t_closed : every (GhostNGram.checkLocal c5720M c5720S 1) c5720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c5720tl c5720tr (by decide +kernel) c5720tl_closed c5720tr_closed
noncomputable def c5720 : VerifiedNonhalting4 := ⟨c5720M,
  GhostNGram.check_neverHalts c5720M c5720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5720t_closed)⟩
noncomputable def c5721M : Machine 4 := unpackMachine4 24450255497
noncomputable def c5721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203c40cd0f343fc00c003c03f3031
noncomputable def c5721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffc3f300c3c330fc0ff
noncomputable def c5721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5721tl c5721tr
noncomputable def c5721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5721t⟩
theorem c5721tl_closed : every (GhostNGram.checkLocal c5721M c5721S 1) c5721tl.values = true := by
  decide +kernel
theorem c5721tr_closed : every (GhostNGram.checkLocal c5721M c5721S 1) c5721tr.values = true := by
  decide +kernel
theorem c5721t_closed : every (GhostNGram.checkLocal c5721M c5721S 1) c5721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5721tl c5721tr (by decide +kernel) c5721tl_closed c5721tr_closed
noncomputable def c5721 : VerifiedNonhalting4 := ⟨c5721M,
  GhostNGram.check_neverHalts c5721M c5721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5721t_closed)⟩
noncomputable def c5722M : Machine 4 := unpackMachine4 24469471217
noncomputable def c5722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0f0c0ce0f38cff00383cd0fc80f100c0330033430e
noncomputable def c5722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c5722t⟩
theorem c5722t_closed : every (GhostNGram.checkLocal c5722M c5722S 1) c5722t.values = true := by
  decide +kernel
noncomputable def c5722 : VerifiedNonhalting4 := ⟨c5722M,
  GhostNGram.check_neverHalts c5722M c5722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5722t_closed)⟩
noncomputable def c5723M : Machine 4 := unpackMachine4 24501471217
noncomputable def c5723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0ff803e03f83c30f343f103343f000c00f003c43f2
noncomputable def c5723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5723t⟩
theorem c5723t_closed : every (GhostNGram.checkLocal c5723M c5723S 1) c5723t.values = true := by
  decide +kernel
noncomputable def c5723 : VerifiedNonhalting4 := ⟨c5723M,
  GhostNGram.check_neverHalts c5723M c5723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5723t_closed)⟩
noncomputable def c5724M : Machine 4 := unpackMachine4 24450335237
noncomputable def c5724tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3303cc3033030cccc330c00c00330000c000c30030c003300cc
noncomputable def c5724tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff703fd003c700f1303c4cfcc0ff300fcc0cf3333ccc3f333fcc
noncomputable def c5724tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c5724tll c5724tlr
noncomputable def c5724trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f0c3fc3ccfc80fc3c3f0f03f230fc8cffd03ff70ffd00fc833f2
noncomputable def c5724trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fff33ffc33ffccffc0fff00fff03ff0c3ff30ff3c3fcc3ff
noncomputable def c5724tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212931) c5724trl c5724trr
noncomputable def c5724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c5724tl c5724tr
noncomputable def c5724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x330ccc00), c5724t⟩
theorem c5724tll_closed : every (GhostNGram.checkLocal c5724M c5724S 2) c5724tll.values = true := by
  decide +kernel
theorem c5724tlr_closed : every (GhostNGram.checkLocal c5724M c5724S 2) c5724tlr.values = true := by
  decide +kernel
theorem c5724tl_closed : every (GhostNGram.checkLocal c5724M c5724S 2) c5724tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c5724tll c5724tlr (by decide +kernel) c5724tll_closed c5724tlr_closed
theorem c5724trl_closed : every (GhostNGram.checkLocal c5724M c5724S 2) c5724trl.values = true := by
  decide +kernel
theorem c5724trr_closed : every (GhostNGram.checkLocal c5724M c5724S 2) c5724trr.values = true := by
  decide +kernel
theorem c5724tr_closed : every (GhostNGram.checkLocal c5724M c5724S 2) c5724tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212931) c5724trl c5724trr (by decide +kernel) c5724trl_closed c5724trr_closed
theorem c5724t_closed : every (GhostNGram.checkLocal c5724M c5724S 2) c5724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c5724tl c5724tr (by decide +kernel) c5724tl_closed c5724tr_closed
noncomputable def c5724 : VerifiedNonhalting4 := ⟨c5724M,
  GhostNGram.check_neverHalts c5724M c5724S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5724t_closed)⟩
noncomputable def c5725M : Machine 4 := unpackMachine4 24549447237
noncomputable def c5725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f2c3c4cf13f303cccf300f1c330c0c033000c00c3030c030ccc
noncomputable def c5725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ffcf0f3fe0f0f0fe3fc80fe0ff8fc3
noncomputable def c5725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5725tl c5725tr
noncomputable def c5725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c5725t⟩
theorem c5725tl_closed : every (GhostNGram.checkLocal c5725M c5725S 1) c5725tl.values = true := by
  decide +kernel
theorem c5725tr_closed : every (GhostNGram.checkLocal c5725M c5725S 1) c5725tr.values = true := by
  decide +kernel
theorem c5725t_closed : every (GhostNGram.checkLocal c5725M c5725S 1) c5725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5725tl c5725tr (by decide +kernel) c5725tl_closed c5725tr_closed
noncomputable def c5725 : VerifiedNonhalting4 := ⟨c5725M,
  GhostNGram.check_neverHalts c5725M c5725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5725t_closed)⟩
noncomputable def c5726M : Machine 4 := unpackMachine4 24549447337
noncomputable def c5726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0ff83f203f83c33f30f0c3330c0c00c000c0c300f1
noncomputable def c5726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c5726t⟩
theorem c5726t_closed : every (GhostNGram.checkLocal c5726M c5726S 1) c5726t.values = true := by
  decide +kernel
noncomputable def c5726 : VerifiedNonhalting4 := ⟨c5726M,
  GhostNGram.check_neverHalts c5726M c5726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5726t_closed)⟩
noncomputable def c5727M : Machine 4 := unpackMachine4 24549447497
noncomputable def c5727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f83feffcb3f23fc80fec0c80f1c3c4cfc00c0c3c3ff03f2
noncomputable def c5727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcffcfc3ff0c3c3300fc03cf0fc3f
noncomputable def c5727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c5727tl c5727tr
noncomputable def c5727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5727t⟩
theorem c5727tl_closed : every (GhostNGram.checkLocal c5727M c5727S 1) c5727tl.values = true := by
  decide +kernel
theorem c5727tr_closed : every (GhostNGram.checkLocal c5727M c5727S 1) c5727tr.values = true := by
  decide +kernel
theorem c5727t_closed : every (GhostNGram.checkLocal c5727M c5727S 1) c5727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c5727tl c5727tr (by decide +kernel) c5727tl_closed c5727tr_closed
noncomputable def c5727 : VerifiedNonhalting4 := ⟨c5727M,
  GhostNGram.check_neverHalts c5727M c5727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5727t_closed)⟩
noncomputable def c5728M : Machine 4 := unpackMachine4 24549447537
noncomputable def c5728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3fe0fc80fe0f0c0f10ff0ffc03f00300fc0c3c33f03f1
noncomputable def c5728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5728t⟩
theorem c5728t_closed : every (GhostNGram.checkLocal c5728M c5728S 1) c5728t.values = true := by
  decide +kernel
noncomputable def c5728 : VerifiedNonhalting4 := ⟨c5728M,
  GhostNGram.check_neverHalts c5728M c5728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5728t_closed)⟩
noncomputable def c5729M : Machine 4 := unpackMachine4 24549447577
noncomputable def c5729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0ff83c333fc0f10fc8cfc00c0c3c3ff00fe
noncomputable def c5729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5729t⟩
theorem c5729t_closed : every (GhostNGram.checkLocal c5729M c5729S 1) c5729t.values = true := by
  decide +kernel
noncomputable def c5729 : VerifiedNonhalting4 := ⟨c5729M,
  GhostNGram.check_neverHalts c5729M c5729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5729t_closed)⟩
noncomputable def c5730M : Machine 4 := unpackMachine4 24549447597
noncomputable def c5730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0ff83c333fc0f10fc8cfc00c0c3c3ff00fe
noncomputable def c5730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5730t⟩
theorem c5730t_closed : every (GhostNGram.checkLocal c5730M c5730S 1) c5730t.values = true := by
  decide +kernel
noncomputable def c5730 : VerifiedNonhalting4 := ⟨c5730M,
  GhostNGram.check_neverHalts c5730M c5730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5730t_closed)⟩
noncomputable def c5731M : Machine 4 := unpackMachine4 25026247237
noncomputable def c5731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c4fcc0f333ccff330cc333300c00c000c0333ccc
noncomputable def c5731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfff3f33fcfff2cfc8ff20fcfff3
noncomputable def c5731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5731tl c5731tr
noncomputable def c5731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5731t⟩
theorem c5731tl_closed : every (GhostNGram.checkLocal c5731M c5731S 1) c5731tl.values = true := by
  decide +kernel
theorem c5731tr_closed : every (GhostNGram.checkLocal c5731M c5731S 1) c5731tr.values = true := by
  decide +kernel
theorem c5731t_closed : every (GhostNGram.checkLocal c5731M c5731S 1) c5731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5731tl c5731tr (by decide +kernel) c5731tl_closed c5731tr_closed
noncomputable def c5731 : VerifiedNonhalting4 := ⟨c5731M,
  GhostNGram.check_neverHalts c5731M c5731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5731t_closed)⟩
noncomputable def c5732M : Machine 4 := unpackMachine4 25026255257
noncomputable def c5732tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310f30fccff30ccc00c000c0333ccc
noncomputable def c5732tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c83cdcf340cdc3c400dc0370cd
noncomputable def c5732tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c5732tll c5732tlr
noncomputable def c5732trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfff20fcb3f23fc83f3
noncomputable def c5732trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c5732tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c5732trl c5732trr
noncomputable def c5732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c5732tl c5732tr
noncomputable def c5732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5732t⟩
theorem c5732tll_closed : every (GhostNGram.checkLocal c5732M c5732S 1) c5732tll.values = true := by
  decide +kernel
theorem c5732tlr_closed : every (GhostNGram.checkLocal c5732M c5732S 1) c5732tlr.values = true := by
  decide +kernel
theorem c5732tl_closed : every (GhostNGram.checkLocal c5732M c5732S 1) c5732tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c5732tll c5732tlr (by decide +kernel) c5732tll_closed c5732tlr_closed
theorem c5732trl_closed : every (GhostNGram.checkLocal c5732M c5732S 1) c5732trl.values = true := by
  decide +kernel
theorem c5732trr_closed : every (GhostNGram.checkLocal c5732M c5732S 1) c5732trr.values = true := by
  decide +kernel
theorem c5732tr_closed : every (GhostNGram.checkLocal c5732M c5732S 1) c5732tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c5732trl c5732trr (by decide +kernel) c5732trl_closed c5732trr_closed
theorem c5732t_closed : every (GhostNGram.checkLocal c5732M c5732S 1) c5732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c5732tl c5732tr (by decide +kernel) c5732tl_closed c5732tr_closed
noncomputable def c5732 : VerifiedNonhalting4 := ⟨c5732M,
  GhostNGram.check_neverHalts c5732M c5732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5732t_closed)⟩
noncomputable def c5733M : Machine 4 := unpackMachine4 25026295257
noncomputable def c5733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc034fcc03c4f3000c0c300cc0ccc
noncomputable def c5733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f203370cdcf343f3
noncomputable def c5733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c5733tl c5733tr
noncomputable def c5733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5733t⟩
theorem c5733tl_closed : every (GhostNGram.checkLocal c5733M c5733S 1) c5733tl.values = true := by
  decide +kernel
theorem c5733tr_closed : every (GhostNGram.checkLocal c5733M c5733S 1) c5733tr.values = true := by
  decide +kernel
theorem c5733t_closed : every (GhostNGram.checkLocal c5733M c5733S 1) c5733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c5733tl c5733tr (by decide +kernel) c5733tl_closed c5733tr_closed
noncomputable def c5733 : VerifiedNonhalting4 := ⟨c5733M,
  GhostNGram.check_neverHalts c5733M c5733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5733t_closed)⟩
noncomputable def c5734M : Machine 4 := unpackMachine4 25026311257
noncomputable def c5734tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3281026c000f0f5b1500002814b633aced522d8ceb3b546c6c0000a052d881f3b548b6207ced522d88000b3c000000006012d8800050c001201bed30004ceb3b54
noncomputable def c5734tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4b6207e1b6a2d881f86da4b620015b6a2d880056da001201e1b6800000653824b620015aa809b5675c4d026cf9d7135b1b3e75c4d6c6d59d71362d880056aa
noncomputable def c5734tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1862673693773) c5734tll c5734tlr
noncomputable def c5734trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x12d8be759b78b62f9d66de2d8800f9b700013acea9d2d8800f9b70012f9d66ddb168000797000e000de5c0000df34834b633ae1b6a2d8ceb86da000159d520c000006f99f
noncomputable def c5734trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x25b59d638db16d6758e36c5a003e38c096be758e36c5af9d638c096ceb3ac76c5b3aceb1c09681f3ac74b6359d66de2d8d6759b76c5a07ceb1c09680038e3
noncomputable def c5734tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1298618807) c5734trl c5734trr
noncomputable def c5734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1290503898) c5734tl c5734tr
noncomputable def c5734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xaceaf9d675981f300de003c0018000), (unpackWindows 6 3 5 0x22d8a5b16c5a04b40048000), c5734t⟩
theorem c5734tll_closed : every (GhostNGram.checkLocal c5734M c5734S 2) c5734tll.values = true := by
  decide +kernel
theorem c5734tlr_closed : every (GhostNGram.checkLocal c5734M c5734S 2) c5734tlr.values = true := by
  decide +kernel
theorem c5734tl_closed : every (GhostNGram.checkLocal c5734M c5734S 2) c5734tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1862673693773) c5734tll c5734tlr (by decide +kernel) c5734tll_closed c5734tlr_closed
theorem c5734trl_closed : every (GhostNGram.checkLocal c5734M c5734S 2) c5734trl.values = true := by
  decide +kernel
theorem c5734trr_closed : every (GhostNGram.checkLocal c5734M c5734S 2) c5734trr.values = true := by
  decide +kernel
theorem c5734tr_closed : every (GhostNGram.checkLocal c5734M c5734S 2) c5734tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1298618807) c5734trl c5734trr (by decide +kernel) c5734trl_closed c5734trr_closed
theorem c5734t_closed : every (GhostNGram.checkLocal c5734M c5734S 2) c5734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1290503898) c5734tl c5734tr (by decide +kernel) c5734tl_closed c5734tr_closed
noncomputable def c5734 : VerifiedNonhalting4 := ⟨c5734M,
  GhostNGram.check_neverHalts c5734M c5734S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5734t_closed)⟩
noncomputable def c5735M : Machine 4 := unpackMachine4 25026375257
noncomputable def c5735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4fcc03c4ff000c0cf00fc0ccc
noncomputable def c5735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f2c3f43fdcff43f3
noncomputable def c5735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c5735tl c5735tr
noncomputable def c5735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5735t⟩
theorem c5735tl_closed : every (GhostNGram.checkLocal c5735M c5735S 1) c5735tl.values = true := by
  decide +kernel
theorem c5735tr_closed : every (GhostNGram.checkLocal c5735M c5735S 1) c5735tr.values = true := by
  decide +kernel
theorem c5735t_closed : every (GhostNGram.checkLocal c5735M c5735S 1) c5735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c5735tl c5735tr (by decide +kernel) c5735tl_closed c5735tr_closed
noncomputable def c5735 : VerifiedNonhalting4 := ⟨c5735M,
  GhostNGram.check_neverHalts c5735M c5735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5735t_closed)⟩
noncomputable def c5736M : Machine 4 := unpackMachine4 25048647277
noncomputable def c5736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0380f103c83f230c433100c0ccc3f30f31
noncomputable def c5736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff0fccc3f033b0cecf38f3f
noncomputable def c5736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c5736tl c5736tr
noncomputable def c5736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5736t⟩
theorem c5736tl_closed : every (GhostNGram.checkLocal c5736M c5736S 1) c5736tl.values = true := by
  decide +kernel
theorem c5736tr_closed : every (GhostNGram.checkLocal c5736M c5736S 1) c5736tr.values = true := by
  decide +kernel
theorem c5736t_closed : every (GhostNGram.checkLocal c5736M c5736S 1) c5736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c5736tl c5736tr (by decide +kernel) c5736tl_closed c5736tr_closed
noncomputable def c5736 : VerifiedNonhalting4 := ⟨c5736M,
  GhostNGram.check_neverHalts c5736M c5736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5736t_closed)⟩
noncomputable def c5737M : Machine 4 := unpackMachine4 25080647277
noncomputable def c5737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fff3fec3f83fe0fcc3f20fc4ff103c40303330fcc33c703e
noncomputable def c5737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5737t⟩
theorem c5737t_closed : every (GhostNGram.checkLocal c5737M c5737S 1) c5737t.values = true := by
  decide +kernel
noncomputable def c5737 : VerifiedNonhalting4 := ⟨c5737M,
  GhostNGram.check_neverHalts c5737M c5737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5737t_closed)⟩
noncomputable def c5738M : Machine 4 := unpackMachine4 25083847277
noncomputable def c5738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f83f23fc80f100c0ccc3f30cf2
noncomputable def c5738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccffcff83f3f0ffcff
noncomputable def c5738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c5738tl c5738tr
noncomputable def c5738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5738t⟩
theorem c5738tl_closed : every (GhostNGram.checkLocal c5738M c5738S 1) c5738tl.values = true := by
  decide +kernel
theorem c5738tr_closed : every (GhostNGram.checkLocal c5738M c5738S 1) c5738tr.values = true := by
  decide +kernel
theorem c5738t_closed : every (GhostNGram.checkLocal c5738M c5738S 1) c5738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c5738tl c5738tr (by decide +kernel) c5738tl_closed c5738tr_closed
noncomputable def c5738 : VerifiedNonhalting4 := ⟨c5738M,
  GhostNGram.check_neverHalts c5738M c5738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5738t_closed)⟩
noncomputable def c5739M : Machine 4 := unpackMachine4 25026295297
noncomputable def c5739tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aaae9fa7a8aaaa01e9ea138a807a7a88f2a01e9ea000069fa18000000000602aa480001808f120000602aaa800050c
noncomputable def c5739tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x23cae9fa53c8f2a01e94f2aaae9fa53c4e2ba7e94f2aaa807a53c8f2ba7e9ea13188000e344c63a7eb8d138a807a53c
noncomputable def c5739tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1342959495080) c5739tlll c5739tllr
noncomputable def c5739tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3f432810262000f9f0098bf43e7c0000000ca05318807a7f0001201cf970004e873e5c0013a7e9f81318e9fa7f0
noncomputable def c5739tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc5543d3f554098bf4fd4555543d3f5540003f4fd25c554000f4979550003d258c78000f4940988f4fd45
noncomputable def c5739tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465926040869) c5739tlrl c5739tlrr
noncomputable def c5739tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1319087172) c5739tll c5739tlr
noncomputable def c5739trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x68653820270fd3f55631e3f4fd5500000194e0b1553f4fd5502703d3f55631e0f4fd555554fd3f5579553f4fd55
noncomputable def c5739trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1a1cee7c003bf43997000001cee7d31e69fa68f8c78000120c0000e774834c780001a3c0038003997
noncomputable def c5739trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465926026371) c5739trll c5739trlr
noncomputable def c5739trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x231e0f4faebc5543d3ebaf9550f4faeb02703d3ebaf9550003aeb0278fd0ff3d5550003aebc554000ebad5550f4faeb
noncomputable def c5739trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x13a1fe3cc098bf4d8f3001201fe3ce31e3f4faebc554fd3ebaf9553f4faeb0270fd3ebac098800d8f3
noncomputable def c5739trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465992411883) c5739trrl c5739trrr
noncomputable def c5739tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42412818383) c5739trl c5739trr
noncomputable def c5739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3939843243349) c5739tl c5739tr
noncomputable def c5739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x69fa00f5a1cc039bf4f1e9efd0c0018000), (unpackWindows 12 3 5 0x8c7804e23caa715aaaa98c4098f2aac554aaa80048000), c5739t⟩
theorem c5739tlll_closed : every (GhostNGram.checkLocal c5739M c5739S 2) c5739tlll.values = true := by
  decide +kernel
theorem c5739tllr_closed : every (GhostNGram.checkLocal c5739M c5739S 2) c5739tllr.values = true := by
  decide +kernel
theorem c5739tll_closed : every (GhostNGram.checkLocal c5739M c5739S 2) c5739tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1342959495080) c5739tlll c5739tllr (by decide +kernel) c5739tlll_closed c5739tllr_closed
theorem c5739tlrl_closed : every (GhostNGram.checkLocal c5739M c5739S 2) c5739tlrl.values = true := by
  decide +kernel
theorem c5739tlrr_closed : every (GhostNGram.checkLocal c5739M c5739S 2) c5739tlrr.values = true := by
  decide +kernel
theorem c5739tlr_closed : every (GhostNGram.checkLocal c5739M c5739S 2) c5739tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465926040869) c5739tlrl c5739tlrr (by decide +kernel) c5739tlrl_closed c5739tlrr_closed
theorem c5739tl_closed : every (GhostNGram.checkLocal c5739M c5739S 2) c5739tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1319087172) c5739tll c5739tlr (by decide +kernel) c5739tll_closed c5739tlr_closed
theorem c5739trll_closed : every (GhostNGram.checkLocal c5739M c5739S 2) c5739trll.values = true := by
  decide +kernel
theorem c5739trlr_closed : every (GhostNGram.checkLocal c5739M c5739S 2) c5739trlr.values = true := by
  decide +kernel
theorem c5739trl_closed : every (GhostNGram.checkLocal c5739M c5739S 2) c5739trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465926026371) c5739trll c5739trlr (by decide +kernel) c5739trll_closed c5739trlr_closed
theorem c5739trrl_closed : every (GhostNGram.checkLocal c5739M c5739S 2) c5739trrl.values = true := by
  decide +kernel
theorem c5739trrr_closed : every (GhostNGram.checkLocal c5739M c5739S 2) c5739trrr.values = true := by
  decide +kernel
theorem c5739trr_closed : every (GhostNGram.checkLocal c5739M c5739S 2) c5739trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465992411883) c5739trrl c5739trrr (by decide +kernel) c5739trrl_closed c5739trrr_closed
theorem c5739tr_closed : every (GhostNGram.checkLocal c5739M c5739S 2) c5739tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42412818383) c5739trl c5739trr (by decide +kernel) c5739trl_closed c5739trr_closed
theorem c5739t_closed : every (GhostNGram.checkLocal c5739M c5739S 2) c5739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3939843243349) c5739tl c5739tr (by decide +kernel) c5739tl_closed c5739tr_closed
noncomputable def c5739 : VerifiedNonhalting4 := ⟨c5739M,
  GhostNGram.check_neverHalts c5739M c5739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5739t_closed)⟩
noncomputable def c5740M : Machine 4 := unpackMachine4 25026311297
noncomputable def c5740tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4fccff30ccc00c0c30f033ccc
noncomputable def c5740tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbf320fcb33203370cd0cc8f32
noncomputable def c5740tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c5740tll c5740tlr
noncomputable def c5740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fffff3cfccff3f3cfff2c0cccf30fcf03f
noncomputable def c5740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5740tl c5740tr
noncomputable def c5740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5740t⟩
theorem c5740tll_closed : every (GhostNGram.checkLocal c5740M c5740S 1) c5740tll.values = true := by
  decide +kernel
theorem c5740tlr_closed : every (GhostNGram.checkLocal c5740M c5740S 1) c5740tlr.values = true := by
  decide +kernel
theorem c5740tl_closed : every (GhostNGram.checkLocal c5740M c5740S 1) c5740tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c5740tll c5740tlr (by decide +kernel) c5740tll_closed c5740tlr_closed
theorem c5740tr_closed : every (GhostNGram.checkLocal c5740M c5740S 1) c5740tr.values = true := by
  decide +kernel
theorem c5740t_closed : every (GhostNGram.checkLocal c5740M c5740S 1) c5740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5740tl c5740tr (by decide +kernel) c5740tl_closed c5740tr_closed
noncomputable def c5740 : VerifiedNonhalting4 := ⟨c5740M,
  GhostNGram.check_neverHalts c5740M c5740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5740t_closed)⟩
noncomputable def c5741M : Machine 4 := unpackMachine4 25026375297
noncomputable def c5741tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf33f0cc0cf30f3ccfcfc3f00c000c330303cfc0f0cc
noncomputable def c5741tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f20fff4fffdffff400f10ff30ffccfff33c0fd
noncomputable def c5741tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c5741tll c5741tlr
noncomputable def c5741trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff303fcc3ff33ffccf3f33c3cff0f30cfcff3f3
noncomputable def c5741trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cffff0ffc0fff33ffc03ff303ffc0ff0c3fcc3ff
noncomputable def c5741tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245823) c5741trl c5741trr
noncomputable def c5741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c5741tl c5741tr
noncomputable def c5741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c5741t⟩
theorem c5741tll_closed : every (GhostNGram.checkLocal c5741M c5741S 2) c5741tll.values = true := by
  decide +kernel
theorem c5741tlr_closed : every (GhostNGram.checkLocal c5741M c5741S 2) c5741tlr.values = true := by
  decide +kernel
theorem c5741tl_closed : every (GhostNGram.checkLocal c5741M c5741S 2) c5741tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c5741tll c5741tlr (by decide +kernel) c5741tll_closed c5741tlr_closed
theorem c5741trl_closed : every (GhostNGram.checkLocal c5741M c5741S 2) c5741trl.values = true := by
  decide +kernel
theorem c5741trr_closed : every (GhostNGram.checkLocal c5741M c5741S 2) c5741trr.values = true := by
  decide +kernel
theorem c5741tr_closed : every (GhostNGram.checkLocal c5741M c5741S 2) c5741tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245823) c5741trl c5741trr (by decide +kernel) c5741trl_closed c5741trr_closed
theorem c5741t_closed : every (GhostNGram.checkLocal c5741M c5741S 2) c5741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c5741tl c5741tr (by decide +kernel) c5741tl_closed c5741tr_closed
noncomputable def c5741 : VerifiedNonhalting4 := ⟨c5741M,
  GhostNGram.check_neverHalts c5741M c5741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5741t_closed)⟩
noncomputable def c5742M : Machine 4 := unpackMachine4 25026391297
noncomputable def c5742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2cfc8ff2c3f70f103f43f2ff33ccc3f33c0c00c0c3033300f1
noncomputable def c5742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ffc0fcff3ffcc3f333cfcf3cfcf0ff
noncomputable def c5742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c5742tl c5742tr
noncomputable def c5742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5742t⟩
theorem c5742tl_closed : every (GhostNGram.checkLocal c5742M c5742S 1) c5742tl.values = true := by
  decide +kernel
theorem c5742tr_closed : every (GhostNGram.checkLocal c5742M c5742S 1) c5742tr.values = true := by
  decide +kernel
theorem c5742t_closed : every (GhostNGram.checkLocal c5742M c5742S 1) c5742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c5742tl c5742tr (by decide +kernel) c5742tl_closed c5742tr_closed
noncomputable def c5742 : VerifiedNonhalting4 := ⟨c5742M,
  GhostNGram.check_neverHalts c5742M c5742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5742t_closed)⟩
noncomputable def c5743M : Machine 4 := unpackMachine4 25026271357
noncomputable def c5743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0fccc3f33fc30d03c8fcc00c0ccc03c43f2
noncomputable def c5743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5743t⟩
theorem c5743t_closed : every (GhostNGram.checkLocal c5743M c5743S 1) c5743t.values = true := by
  decide +kernel
noncomputable def c5743 : VerifiedNonhalting4 := ⟨c5743M,
  GhostNGram.check_neverHalts c5743M c5743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5743t_closed)⟩
noncomputable def c5744M : Machine 4 := unpackMachine4 25026351357
noncomputable def c5744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff0fc833d33c8fcc00c0ccc03c4ff2
noncomputable def c5744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5744t⟩
theorem c5744t_closed : every (GhostNGram.checkLocal c5744M c5744S 1) c5744t.values = true := by
  decide +kernel
noncomputable def c5744 : VerifiedNonhalting4 := ⟨c5744M,
  GhostNGram.check_neverHalts c5744M c5744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5744t_closed)⟩
noncomputable def c5745M : Machine 4 := unpackMachine4 25035847377
noncomputable def c5745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0fccc3f33fc0f20fc8fcc00c0ccc03c430e
noncomputable def c5745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5745t⟩
theorem c5745t_closed : every (GhostNGram.checkLocal c5745M c5745S 1) c5745t.values = true := by
  decide +kernel
noncomputable def c5745 : VerifiedNonhalting4 := ⟨c5745M,
  GhostNGram.check_neverHalts c5745M c5745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5745t_closed)⟩
noncomputable def c5746M : Machine 4 := unpackMachine4 25067847377
noncomputable def c5746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff3fc8cf20fc8fcc00c0ccc03c433e
noncomputable def c5746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5746t⟩
theorem c5746t_closed : every (GhostNGram.checkLocal c5746M c5746S 1) c5746t.values = true := by
  decide +kernel
noncomputable def c5746 : VerifiedNonhalting4 := ⟨c5746M,
  GhostNGram.check_neverHalts c5746M c5746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5746t_closed)⟩
noncomputable def c5747M : Machine 4 := unpackMachine4 25026295437
noncomputable def c5747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c33f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c5747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc3f3ff343f233ffccd0f340f13ff3ffc3334fcd
noncomputable def c5747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c5747tl c5747tr
noncomputable def c5747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5747t⟩
theorem c5747tl_closed : every (GhostNGram.checkLocal c5747M c5747S 1) c5747tl.values = true := by
  decide +kernel
theorem c5747tr_closed : every (GhostNGram.checkLocal c5747M c5747S 1) c5747tr.values = true := by
  decide +kernel
theorem c5747t_closed : every (GhostNGram.checkLocal c5747M c5747S 1) c5747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c5747tl c5747tr (by decide +kernel) c5747tl_closed c5747tr_closed
noncomputable def c5747 : VerifiedNonhalting4 := ⟨c5747M,
  GhostNGram.check_neverHalts c5747M c5747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5747t_closed)⟩
noncomputable def c5748M : Machine 4 := unpackMachine4 25026303437
noncomputable def c5748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03400d30340313ff3ffc03c4cfcf0f3f3cf3c0030f0c3f30ffc3cfc
noncomputable def c5748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff3cfc3f330fc0ff03c8fcdff34ccd3c37f0df3343f2
noncomputable def c5748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c5748tl c5748tr
noncomputable def c5748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5748t⟩
theorem c5748tl_closed : every (GhostNGram.checkLocal c5748M c5748S 1) c5748tl.values = true := by
  decide +kernel
theorem c5748tr_closed : every (GhostNGram.checkLocal c5748M c5748S 1) c5748tr.values = true := by
  decide +kernel
theorem c5748t_closed : every (GhostNGram.checkLocal c5748M c5748S 1) c5748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c5748tl c5748tr (by decide +kernel) c5748tl_closed c5748tr_closed
noncomputable def c5748 : VerifiedNonhalting4 := ⟨c5748M,
  GhostNGram.check_neverHalts c5748M c5748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5748t_closed)⟩
noncomputable def c5749M : Machine 4 := unpackMachine4 25026375437
noncomputable def c5749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f233f7cfd0fcfffc0ff0ffc33f0030f0c3c3cf3f00f1
noncomputable def c5749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5749t⟩
theorem c5749t_closed : every (GhostNGram.checkLocal c5749M c5749S 1) c5749t.values = true := by
  decide +kernel
noncomputable def c5749 : VerifiedNonhalting4 := ⟨c5749M,
  GhostNGram.check_neverHalts c5749M c5749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5749t_closed)⟩
noncomputable def c5750M : Machine 4 := unpackMachine4 25026383437
noncomputable def c5750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c5750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcccff0fffffdf3f43fd3ff43f2
noncomputable def c5750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5750tl c5750tr
noncomputable def c5750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5750t⟩
theorem c5750tl_closed : every (GhostNGram.checkLocal c5750M c5750S 1) c5750tl.values = true := by
  decide +kernel
theorem c5750tr_closed : every (GhostNGram.checkLocal c5750M c5750S 1) c5750tr.values = true := by
  decide +kernel
theorem c5750t_closed : every (GhostNGram.checkLocal c5750M c5750S 1) c5750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5750tl c5750tr (by decide +kernel) c5750tl_closed c5750tr_closed
noncomputable def c5750 : VerifiedNonhalting4 := ⟨c5750M,
  GhostNGram.check_neverHalts c5750M c5750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5750t_closed)⟩
noncomputable def c5751M : Machine 4 := unpackMachine4 25026263457
noncomputable def c5751tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3703103c70f13ff3ffc00c0cfcf3f0031
noncomputable def c5751tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2cf37fcd03cbccdf0340cdc3343cd
noncomputable def c5751tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c5751tll c5751tlr
noncomputable def c5751trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fccff2f3c83f2cfcbff2
noncomputable def c5751trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c5751tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c5751trl c5751trr
noncomputable def c5751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c5751tl c5751tr
noncomputable def c5751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5751t⟩
theorem c5751tll_closed : every (GhostNGram.checkLocal c5751M c5751S 1) c5751tll.values = true := by
  decide +kernel
theorem c5751tlr_closed : every (GhostNGram.checkLocal c5751M c5751S 1) c5751tlr.values = true := by
  decide +kernel
theorem c5751tl_closed : every (GhostNGram.checkLocal c5751M c5751S 1) c5751tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c5751tll c5751tlr (by decide +kernel) c5751tll_closed c5751tlr_closed
theorem c5751trl_closed : every (GhostNGram.checkLocal c5751M c5751S 1) c5751trl.values = true := by
  decide +kernel
theorem c5751trr_closed : every (GhostNGram.checkLocal c5751M c5751S 1) c5751trr.values = true := by
  decide +kernel
theorem c5751tr_closed : every (GhostNGram.checkLocal c5751M c5751S 1) c5751tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c5751trl c5751trr (by decide +kernel) c5751trl_closed c5751trr_closed
theorem c5751t_closed : every (GhostNGram.checkLocal c5751M c5751S 1) c5751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c5751tl c5751tr (by decide +kernel) c5751tl_closed c5751tr_closed
noncomputable def c5751 : VerifiedNonhalting4 := ⟨c5751M,
  GhostNGram.check_neverHalts c5751M c5751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5751t_closed)⟩
noncomputable def c5752M : Machine 4 := unpackMachine4 25026303457
noncomputable def c5752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc34c0df034f0d00c40f100c0cfc3ff000d
noncomputable def c5752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff0fccc3fff340f20fc8f3f
noncomputable def c5752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5752tl c5752tr
noncomputable def c5752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5752t⟩
theorem c5752tl_closed : every (GhostNGram.checkLocal c5752M c5752S 1) c5752tl.values = true := by
  decide +kernel
theorem c5752tr_closed : every (GhostNGram.checkLocal c5752M c5752S 1) c5752tr.values = true := by
  decide +kernel
theorem c5752t_closed : every (GhostNGram.checkLocal c5752M c5752S 1) c5752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5752tl c5752tr (by decide +kernel) c5752tl_closed c5752tr_closed
noncomputable def c5752 : VerifiedNonhalting4 := ⟨c5752M,
  GhostNGram.check_neverHalts c5752M c5752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5752t_closed)⟩
noncomputable def c5753M : Machine 4 := unpackMachine4 25026319457
noncomputable def c5753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcf3f0fccc3f03fffcdfc37ccd03c403033f0ffcf0343f2
noncomputable def c5753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5753t⟩
theorem c5753t_closed : every (GhostNGram.checkLocal c5753M c5753S 1) c5753t.values = true := by
  decide +kernel
noncomputable def c5753 : VerifiedNonhalting4 := ⟨c5753M,
  GhostNGram.check_neverHalts c5753M c5753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5753t_closed)⟩
noncomputable def c5754M : Machine 4 := unpackMachine4 25026359457
noncomputable def c5754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf0f4cfdf3f4ffc00c3c3033f00f1
noncomputable def c5754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c5754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5754tl c5754tr
noncomputable def c5754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5754t⟩
theorem c5754tl_closed : every (GhostNGram.checkLocal c5754M c5754S 1) c5754tl.values = true := by
  decide +kernel
theorem c5754tr_closed : every (GhostNGram.checkLocal c5754M c5754S 1) c5754tr.values = true := by
  decide +kernel
theorem c5754t_closed : every (GhostNGram.checkLocal c5754M c5754S 1) c5754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5754tl c5754tr (by decide +kernel) c5754tl_closed c5754tr_closed
noncomputable def c5754 : VerifiedNonhalting4 := ⟨c5754M,
  GhostNGram.check_neverHalts c5754M c5754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5754t_closed)⟩
noncomputable def c5755M : Machine 4 := unpackMachine4 25026375457
noncomputable def c5755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0fc83f333ffc3df3f4ffc00c0cfc03c7ffd
noncomputable def c5755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5755t⟩
theorem c5755t_closed : every (GhostNGram.checkLocal c5755M c5755S 1) c5755t.values = true := by
  decide +kernel
noncomputable def c5755 : VerifiedNonhalting4 := ⟨c5755M,
  GhostNGram.check_neverHalts c5755M c5755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5755t_closed)⟩
noncomputable def c5756M : Machine 4 := unpackMachine4 25026383457
noncomputable def c5756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f23ff7ffd0fcfcfdf0f4cfd03c403033f0ffc0fc43fd
noncomputable def c5756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5756t⟩
theorem c5756t_closed : every (GhostNGram.checkLocal c5756M c5756S 1) c5756t.values = true := by
  decide +kernel
noncomputable def c5756 : VerifiedNonhalting4 := ⟨c5756M,
  GhostNGram.check_neverHalts c5756M c5756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5756t_closed)⟩
noncomputable def c5757M : Machine 4 := unpackMachine4 25026399457
noncomputable def c5757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0fc83f333ffc3df3f4ffc00c0cfc03c7ffd
noncomputable def c5757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5757t⟩
theorem c5757t_closed : every (GhostNGram.checkLocal c5757M c5757S 1) c5757t.values = true := by
  decide +kernel
noncomputable def c5757 : VerifiedNonhalting4 := ⟨c5757M,
  GhostNGram.check_neverHalts c5757M c5757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5757t_closed)⟩
noncomputable def c5758M : Machine 4 := unpackMachine4 25045447477
noncomputable def c5758tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3ce3ff38fff200fc8f3f23c3383ffc003c43f3c000c0333c0cff0f0f2
noncomputable def c5758tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcffc0fff0fffc03ff0cffcf0fffc0fc30fffc3fcf3ff
noncomputable def c5758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c5758tl c5758tr
noncomputable def c5758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c5758t⟩
theorem c5758tl_closed : every (GhostNGram.checkLocal c5758M c5758S 2) c5758tl.values = true := by
  decide +kernel
theorem c5758tr_closed : every (GhostNGram.checkLocal c5758M c5758S 2) c5758tr.values = true := by
  decide +kernel
theorem c5758t_closed : every (GhostNGram.checkLocal c5758M c5758S 2) c5758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c5758tl c5758tr (by decide +kernel) c5758tl_closed c5758tr_closed
noncomputable def c5758 : VerifiedNonhalting4 := ⟨c5758M,
  GhostNGram.check_neverHalts c5758M c5758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5758t_closed)⟩
noncomputable def c5759M : Machine 4 := unpackMachine4 25055047477
noncomputable def c5759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcf3f0fccc3f03ffccef03bf0e03c403033f0ffc0fcbfce
noncomputable def c5759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5759t⟩
theorem c5759t_closed : every (GhostNGram.checkLocal c5759M c5759S 1) c5759t.values = true := by
  decide +kernel
noncomputable def c5759 : VerifiedNonhalting4 := ⟨c5759M,
  GhostNGram.check_neverHalts c5759M c5759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5759t_closed)⟩
noncomputable def c5760M : Machine 4 := unpackMachine4 25071047477
noncomputable def c5760tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0fcf3fe3fff80ff3003c403f2000c033fc0fff0f0fe
noncomputable def c5760tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cffcf3ff3c3fff0ff00ffff3ff
noncomputable def c5760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12543) c5760tl c5760tr
noncomputable def c5760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c5760t⟩
theorem c5760tl_closed : every (GhostNGram.checkLocal c5760M c5760S 2) c5760tl.values = true := by
  decide +kernel
theorem c5760tr_closed : every (GhostNGram.checkLocal c5760M c5760S 2) c5760tr.values = true := by
  decide +kernel
theorem c5760t_closed : every (GhostNGram.checkLocal c5760M c5760S 2) c5760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12543) c5760tl c5760tr (by decide +kernel) c5760tl_closed c5760tr_closed
noncomputable def c5760 : VerifiedNonhalting4 := ⟨c5760M,
  GhostNGram.check_neverHalts c5760M c5760S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5760t_closed)⟩
noncomputable def c5761M : Machine 4 := unpackMachine4 25077447477
noncomputable def c5761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcffffff83f333fc3f2f0f8ffc00c0cfc03c7cfe
noncomputable def c5761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5761t⟩
theorem c5761t_closed : every (GhostNGram.checkLocal c5761M c5761S 1) c5761t.values = true := by
  decide +kernel
noncomputable def c5761 : VerifiedNonhalting4 := ⟨c5761M,
  GhostNGram.check_neverHalts c5761M c5761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5761t_closed)⟩
noncomputable def c5762M : Machine 4 := unpackMachine4 25083847477
noncomputable def c5762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3fffff83fe3ff83f333f83f2f0f8ffc00c0cfc03c7cfe
noncomputable def c5762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5762t⟩
theorem c5762t_closed : every (GhostNGram.checkLocal c5762M c5762S 1) c5762t.values = true := by
  decide +kernel
noncomputable def c5762 : VerifiedNonhalting4 := ⟨c5762M,
  GhostNGram.check_neverHalts c5762M c5762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5762t_closed)⟩
noncomputable def c5763M : Machine 4 := unpackMachine4 25087047477
noncomputable def c5763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcffffff83f333fc3f2f0f8ffc00c0cfc03c7cfe
noncomputable def c5763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5763t⟩
theorem c5763t_closed : every (GhostNGram.checkLocal c5763M c5763S 1) c5763t.values = true := by
  decide +kernel
noncomputable def c5763 : VerifiedNonhalting4 := ⟨c5763M,
  GhostNGram.check_neverHalts c5763M c5763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5763t_closed)⟩
noncomputable def c5764M : Machine 4 := unpackMachine4 25026247497
noncomputable def c5764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f20fccffc00c0cfc03c7c3f
noncomputable def c5764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5764t⟩
theorem c5764t_closed : every (GhostNGram.checkLocal c5764M c5764S 1) c5764t.values = true := by
  decide +kernel
noncomputable def c5764 : VerifiedNonhalting4 := ⟨c5764M,
  GhostNGram.check_neverHalts c5764M c5764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5764t_closed)⟩
noncomputable def c5765M : Machine 4 := unpackMachine4 25090255237
noncomputable def c5765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdff34ccd03c70f1f3370cc0f3300c00c000c03333cc
noncomputable def c5765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfff3f33fcfff2cfc8ff20fcfff3
noncomputable def c5765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5765tl c5765tr
noncomputable def c5765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5765t⟩
theorem c5765tl_closed : every (GhostNGram.checkLocal c5765M c5765S 1) c5765tl.values = true := by
  decide +kernel
theorem c5765tr_closed : every (GhostNGram.checkLocal c5765M c5765S 1) c5765tr.values = true := by
  decide +kernel
theorem c5765t_closed : every (GhostNGram.checkLocal c5765M c5765S 1) c5765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5765tl c5765tr (by decide +kernel) c5765tl_closed c5765tr_closed
noncomputable def c5765 : VerifiedNonhalting4 := ⟨c5765M,
  GhostNGram.check_neverHalts c5765M c5765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5765t_closed)⟩
noncomputable def c5766M : Machine 4 := unpackMachine4 25090255257
noncomputable def c5766tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10f333cc00c40cc00c000cc0330cc
noncomputable def c5766tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8fcdff37ccd00340cd33343cd
noncomputable def c5766tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c5766tll c5766tlr
noncomputable def c5766trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfff20fcb3f23fc83f3
noncomputable def c5766trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c5766tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c5766trl c5766trr
noncomputable def c5766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c5766tl c5766tr
noncomputable def c5766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5766t⟩
theorem c5766tll_closed : every (GhostNGram.checkLocal c5766M c5766S 1) c5766tll.values = true := by
  decide +kernel
theorem c5766tlr_closed : every (GhostNGram.checkLocal c5766M c5766S 1) c5766tlr.values = true := by
  decide +kernel
theorem c5766tl_closed : every (GhostNGram.checkLocal c5766M c5766S 1) c5766tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c5766tll c5766tlr (by decide +kernel) c5766tll_closed c5766tlr_closed
theorem c5766trl_closed : every (GhostNGram.checkLocal c5766M c5766S 1) c5766trl.values = true := by
  decide +kernel
theorem c5766trr_closed : every (GhostNGram.checkLocal c5766M c5766S 1) c5766trr.values = true := by
  decide +kernel
theorem c5766tr_closed : every (GhostNGram.checkLocal c5766M c5766S 1) c5766tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c5766trl c5766trr (by decide +kernel) c5766trl_closed c5766trr_closed
theorem c5766t_closed : every (GhostNGram.checkLocal c5766M c5766S 1) c5766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c5766tl c5766tr (by decide +kernel) c5766tl_closed c5766tr_closed
noncomputable def c5766 : VerifiedNonhalting4 := ⟨c5766M,
  GhostNGram.check_neverHalts c5766M c5766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5766t_closed)⟩
noncomputable def c5767M : Machine 4 := unpackMachine4 25090255337
noncomputable def c5767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cc0c3330cc33000c00c0c303cc300c
noncomputable def c5767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f20334ccd3f343f3
noncomputable def c5767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c5767tl c5767tr
noncomputable def c5767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5767t⟩
theorem c5767tl_closed : every (GhostNGram.checkLocal c5767M c5767S 1) c5767tl.values = true := by
  decide +kernel
theorem c5767tr_closed : every (GhostNGram.checkLocal c5767M c5767S 1) c5767tr.values = true := by
  decide +kernel
theorem c5767t_closed : every (GhostNGram.checkLocal c5767M c5767S 1) c5767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c5767tl c5767tr (by decide +kernel) c5767tl_closed c5767tr_closed
noncomputable def c5767 : VerifiedNonhalting4 := ⟨c5767M,
  GhostNGram.check_neverHalts c5767M c5767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5767t_closed)⟩
noncomputable def c5768M : Machine 4 := unpackMachine4 25090255437
noncomputable def c5768tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f0c3cf0f003c00c0c30f0c303c
noncomputable def c5768tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f10337ffcf3f33fc3ff00f1
noncomputable def c5768tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c5768tll c5768tlr
noncomputable def c5768trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccff2ffc83f2f334fcdff373f2
noncomputable def c5768trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff3fcfff333fc3ff
noncomputable def c5768tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c5768trl c5768trr
noncomputable def c5768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c5768tl c5768tr
noncomputable def c5768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5768t⟩
theorem c5768tll_closed : every (GhostNGram.checkLocal c5768M c5768S 1) c5768tll.values = true := by
  decide +kernel
theorem c5768tlr_closed : every (GhostNGram.checkLocal c5768M c5768S 1) c5768tlr.values = true := by
  decide +kernel
theorem c5768tl_closed : every (GhostNGram.checkLocal c5768M c5768S 1) c5768tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c5768tll c5768tlr (by decide +kernel) c5768tll_closed c5768tlr_closed
theorem c5768trl_closed : every (GhostNGram.checkLocal c5768M c5768S 1) c5768trl.values = true := by
  decide +kernel
theorem c5768trr_closed : every (GhostNGram.checkLocal c5768M c5768S 1) c5768trr.values = true := by
  decide +kernel
theorem c5768tr_closed : every (GhostNGram.checkLocal c5768M c5768S 1) c5768tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c5768trl c5768trr (by decide +kernel) c5768trl_closed c5768trr_closed
theorem c5768t_closed : every (GhostNGram.checkLocal c5768M c5768S 1) c5768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c5768tl c5768tr (by decide +kernel) c5768tl_closed c5768tr_closed
noncomputable def c5768 : VerifiedNonhalting4 := ⟨c5768M,
  GhostNGram.check_neverHalts c5768M c5768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5768t_closed)⟩
noncomputable def c5769M : Machine 4 := unpackMachine4 25090255537
noncomputable def c5769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc03f30fc0ff0ff000c0cf00fc303c
noncomputable def c5769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcccff0ffcfcd0fc4ccd0f343f2
noncomputable def c5769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c5769tl c5769tr
noncomputable def c5769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5769t⟩
theorem c5769tl_closed : every (GhostNGram.checkLocal c5769M c5769S 1) c5769tl.values = true := by
  decide +kernel
theorem c5769tr_closed : every (GhostNGram.checkLocal c5769M c5769S 1) c5769tr.values = true := by
  decide +kernel
theorem c5769t_closed : every (GhostNGram.checkLocal c5769M c5769S 1) c5769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c5769tl c5769tr (by decide +kernel) c5769tl_closed c5769tr_closed
noncomputable def c5769 : VerifiedNonhalting4 := ⟨c5769M,
  GhostNGram.check_neverHalts c5769M c5769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5769t_closed)⟩
noncomputable def c5770M : Machine 4 := unpackMachine4 25090255577
noncomputable def c5770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8ccd3f373fc00c303cc3f00f1
noncomputable def c5770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3fc83f3f0ffcff
noncomputable def c5770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5770tl c5770tr
noncomputable def c5770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5770t⟩
theorem c5770tl_closed : every (GhostNGram.checkLocal c5770M c5770S 1) c5770tl.values = true := by
  decide +kernel
theorem c5770tr_closed : every (GhostNGram.checkLocal c5770M c5770S 1) c5770tr.values = true := by
  decide +kernel
theorem c5770t_closed : every (GhostNGram.checkLocal c5770M c5770S 1) c5770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5770tl c5770tr (by decide +kernel) c5770tl_closed c5770tr_closed
noncomputable def c5770 : VerifiedNonhalting4 := ⟨c5770M,
  GhostNGram.check_neverHalts c5770M c5770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5770t_closed)⟩
noncomputable def c5771M : Machine 4 := unpackMachine4 25109471217
noncomputable def c5771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe3334fcd0fc80f100c0c303cc00cd
noncomputable def c5771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fff3ce0c3b30ec3383f3
noncomputable def c5771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c5771tl c5771tr
noncomputable def c5771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5771t⟩
theorem c5771tl_closed : every (GhostNGram.checkLocal c5771M c5771S 1) c5771tl.values = true := by
  decide +kernel
theorem c5771tr_closed : every (GhostNGram.checkLocal c5771M c5771S 1) c5771tr.values = true := by
  decide +kernel
theorem c5771t_closed : every (GhostNGram.checkLocal c5771M c5771S 1) c5771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c5771tl c5771tr (by decide +kernel) c5771tl_closed c5771tr_closed
noncomputable def c5771 : VerifiedNonhalting4 := ⟨c5771M,
  GhostNGram.check_neverHalts c5771M c5771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5771t_closed)⟩
noncomputable def c5772M : Machine 4 := unpackMachine4 25141471217
noncomputable def c5772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0fc4ccd0f34ff000c0cf00fc00f1
noncomputable def c5772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcccff0ffc3fec0f80fec3fb3fe
noncomputable def c5772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5772tl c5772tr
noncomputable def c5772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5772t⟩
theorem c5772tl_closed : every (GhostNGram.checkLocal c5772M c5772S 1) c5772tl.values = true := by
  decide +kernel
theorem c5772tr_closed : every (GhostNGram.checkLocal c5772M c5772S 1) c5772tr.values = true := by
  decide +kernel
theorem c5772t_closed : every (GhostNGram.checkLocal c5772M c5772S 1) c5772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5772tl c5772tr (by decide +kernel) c5772tl_closed c5772tr_closed
noncomputable def c5772 : VerifiedNonhalting4 := ⟨c5772M,
  GhostNGram.check_neverHalts c5772M c5772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5772t_closed)⟩
noncomputable def c5773M : Machine 4 := unpackMachine4 25109479217
noncomputable def c5773tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc34f30dcc037f00d0cc37f330cc0c73330000c033303ccc000f1
noncomputable def c5773tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f230338fccdff33433cdf33343ccd3c3340ccd333373ccd
noncomputable def c5773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258829) c5773tll c5773tlr
noncomputable def c5773trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3ccfcf3333cfccf30f3ccf0f3fc3ccc0f3300cfc033f03cc0cf3
noncomputable def c5773trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff00ffcc33ff0cfcc0fff00fc033f0cfcf33f303fcf033f
noncomputable def c5773tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261363) c5773trl c5773trr
noncomputable def c5773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245966) c5773tl c5773tr
noncomputable def c5773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 7 3 2 0x3f3f30fc300), c5773t⟩
theorem c5773tll_closed : every (GhostNGram.checkLocal c5773M c5773S 2) c5773tll.values = true := by
  decide +kernel
theorem c5773tlr_closed : every (GhostNGram.checkLocal c5773M c5773S 2) c5773tlr.values = true := by
  decide +kernel
theorem c5773tl_closed : every (GhostNGram.checkLocal c5773M c5773S 2) c5773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258829) c5773tll c5773tlr (by decide +kernel) c5773tll_closed c5773tlr_closed
theorem c5773trl_closed : every (GhostNGram.checkLocal c5773M c5773S 2) c5773trl.values = true := by
  decide +kernel
theorem c5773trr_closed : every (GhostNGram.checkLocal c5773M c5773S 2) c5773trr.values = true := by
  decide +kernel
theorem c5773tr_closed : every (GhostNGram.checkLocal c5773M c5773S 2) c5773tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261363) c5773trl c5773trr (by decide +kernel) c5773trl_closed c5773trr_closed
theorem c5773t_closed : every (GhostNGram.checkLocal c5773M c5773S 2) c5773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245966) c5773tl c5773tr (by decide +kernel) c5773tl_closed c5773tr_closed
noncomputable def c5773 : VerifiedNonhalting4 := ⟨c5773M,
  GhostNGram.check_neverHalts c5773M c5773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5773t_closed)⟩
noncomputable def c5774M : Machine 4 := unpackMachine4 25141479217
noncomputable def c5774tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03fbffcd00fc83fcd3cf37f3cd3ff37f0cdfc034f0cdcc0c400303cfc3f3f0003c433cd
noncomputable def c5774tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0ffc03ff30fffc0fff00fcc0ff0c3fcfff303fcc3ff33cfccf0f3fc3cc33f3fcfcffff3
noncomputable def c5774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c5774tl c5774tr
noncomputable def c5774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c5774t⟩
theorem c5774tl_closed : every (GhostNGram.checkLocal c5774M c5774S 2) c5774tl.values = true := by
  decide +kernel
theorem c5774tr_closed : every (GhostNGram.checkLocal c5774M c5774S 2) c5774tr.values = true := by
  decide +kernel
theorem c5774t_closed : every (GhostNGram.checkLocal c5774M c5774S 2) c5774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c5774tl c5774tr (by decide +kernel) c5774tl_closed c5774tr_closed
noncomputable def c5774 : VerifiedNonhalting4 := ⟨c5774M,
  GhostNGram.check_neverHalts c5774M c5774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5774t_closed)⟩
noncomputable def c5775M : Machine 4 := unpackMachine4 25090295277
noncomputable def c5775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0fccc3f33fcfcd03c80f100c030c33343f2
noncomputable def c5775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5775t⟩
theorem c5775t_closed : every (GhostNGram.checkLocal c5775M c5775S 1) c5775t.values = true := by
  decide +kernel
noncomputable def c5775 : VerifiedNonhalting4 := ⟨c5775M,
  GhostNGram.check_neverHalts c5775M c5775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5775t_closed)⟩
noncomputable def c5776M : Machine 4 := unpackMachine4 25090295477
noncomputable def c5776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff0fc8fcd33c80f100c033c3334ff2
noncomputable def c5776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5776t⟩
theorem c5776t_closed : every (GhostNGram.checkLocal c5776M c5776S 1) c5776t.values = true := by
  decide +kernel
noncomputable def c5776 : VerifiedNonhalting4 := ⟨c5776M,
  GhostNGram.check_neverHalts c5776M c5776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5776t_closed)⟩
noncomputable def c5777M : Machine 4 := unpackMachine4 25125511217
noncomputable def c5777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf34fcdf034ccdf334ff0ffc0cf000c3c30f3c00f1
noncomputable def c5777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc3f33fcccff0cf8f3e0cc83f230f8cf3
noncomputable def c5777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c5777tl c5777tr
noncomputable def c5777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5777t⟩
theorem c5777tl_closed : every (GhostNGram.checkLocal c5777M c5777S 1) c5777tl.values = true := by
  decide +kernel
theorem c5777tr_closed : every (GhostNGram.checkLocal c5777M c5777S 1) c5777tr.values = true := by
  decide +kernel
theorem c5777t_closed : every (GhostNGram.checkLocal c5777M c5777S 1) c5777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c5777tl c5777tr (by decide +kernel) c5777tl_closed c5777tr_closed
noncomputable def c5777 : VerifiedNonhalting4 := ⟨c5777M,
  GhostNGram.check_neverHalts c5777M c5777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5777t_closed)⟩
noncomputable def c5778M : Machine 4 := unpackMachine4 25090335237
noncomputable def c5778tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303ccf0f33f0ccf0330f0cc00f33c00c00330000c000c30030c003300cc
noncomputable def c5778tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3fd0fff433fdc03c7c0f1ccff4ffccfff330fccfcf300fccf3f3000f1
noncomputable def c5778tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c5778tll c5778tlr
noncomputable def c5778trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ffcc3fcfff3c3fcfcff3fffccf3f2fcfcb03f2ffff403f2f0fc80ff3
noncomputable def c5778trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffff3ffc3fffcfffff3ff03fffc3ff00fff03ff3cfff0fff
noncomputable def c5778tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258303) c5778trl c5778trr
noncomputable def c5778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212989) c5778tl c5778tr
noncomputable def c5778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c5778t⟩
theorem c5778tll_closed : every (GhostNGram.checkLocal c5778M c5778S 2) c5778tll.values = true := by
  decide +kernel
theorem c5778tlr_closed : every (GhostNGram.checkLocal c5778M c5778S 2) c5778tlr.values = true := by
  decide +kernel
theorem c5778tl_closed : every (GhostNGram.checkLocal c5778M c5778S 2) c5778tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c5778tll c5778tlr (by decide +kernel) c5778tll_closed c5778tlr_closed
theorem c5778trl_closed : every (GhostNGram.checkLocal c5778M c5778S 2) c5778trl.values = true := by
  decide +kernel
theorem c5778trr_closed : every (GhostNGram.checkLocal c5778M c5778S 2) c5778trr.values = true := by
  decide +kernel
theorem c5778tr_closed : every (GhostNGram.checkLocal c5778M c5778S 2) c5778tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258303) c5778trl c5778trr (by decide +kernel) c5778trl_closed c5778trr_closed
theorem c5778t_closed : every (GhostNGram.checkLocal c5778M c5778S 2) c5778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212989) c5778tl c5778tr (by decide +kernel) c5778tl_closed c5778tr_closed
noncomputable def c5778 : VerifiedNonhalting4 := ⟨c5778M,
  GhostNGram.check_neverHalts c5778M c5778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5778t_closed)⟩
noncomputable def c5779M : Machine 4 := unpackMachine4 25090335337
noncomputable def c5779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f233f4ffd0fcffccfc33cccf0300300030c0c3c300f1
noncomputable def c5779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5779t⟩
theorem c5779t_closed : every (GhostNGram.checkLocal c5779M c5779S 1) c5779t.values = true := by
  decide +kernel
noncomputable def c5779 : VerifiedNonhalting4 := ⟨c5779M,
  GhostNGram.check_neverHalts c5779M c5779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5779t_closed)⟩
noncomputable def c5780M : Machine 4 := unpackMachine4 25090335497
noncomputable def c5780tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0fc3ffd00fc80ff33fff000f1000c0f0fc3cff033fd
noncomputable def c5780tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cffcf3ff3c3fff0ff00ffff3ff
noncomputable def c5780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12543) c5780tl c5780tr
noncomputable def c5780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c5780t⟩
theorem c5780tl_closed : every (GhostNGram.checkLocal c5780M c5780S 2) c5780tl.values = true := by
  decide +kernel
theorem c5780tr_closed : every (GhostNGram.checkLocal c5780M c5780S 2) c5780tr.values = true := by
  decide +kernel
theorem c5780t_closed : every (GhostNGram.checkLocal c5780M c5780S 2) c5780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12543) c5780tl c5780tr (by decide +kernel) c5780tl_closed c5780tr_closed
noncomputable def c5780 : VerifiedNonhalting4 := ⟨c5780M,
  GhostNGram.check_neverHalts c5780M c5780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5780t_closed)⟩
noncomputable def c5781M : Machine 4 := unpackMachine4 25090335537
noncomputable def c5781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c03f0f0f3cfc
noncomputable def c5781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f20fc4cfd3ff43f3
noncomputable def c5781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c5781tl c5781tr
noncomputable def c5781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5781t⟩
theorem c5781tl_closed : every (GhostNGram.checkLocal c5781M c5781S 1) c5781tl.values = true := by
  decide +kernel
theorem c5781tr_closed : every (GhostNGram.checkLocal c5781M c5781S 1) c5781tr.values = true := by
  decide +kernel
theorem c5781t_closed : every (GhostNGram.checkLocal c5781M c5781S 1) c5781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c5781tl c5781tr (by decide +kernel) c5781tl_closed c5781tr_closed
noncomputable def c5781 : VerifiedNonhalting4 := ⟨c5781M,
  GhostNGram.check_neverHalts c5781M c5781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5781t_closed)⟩
noncomputable def c5782M : Machine 4 := unpackMachine4 25090359217
noncomputable def c5782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f20fcccfd00c00f13ff7c3f
noncomputable def c5782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5782t⟩
theorem c5782t_closed : every (GhostNGram.checkLocal c5782M c5782S 1) c5782t.values = true := by
  decide +kernel
noncomputable def c5782 : VerifiedNonhalting4 := ⟨c5782M,
  GhostNGram.check_neverHalts c5782M c5782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5782t_closed)⟩
noncomputable def c5783M : Machine 4 := unpackMachine4 25090375437
noncomputable def c5783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c30f0f3cfc
noncomputable def c5783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f233f7cfd3ff43f3
noncomputable def c5783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c5783tl c5783tr
noncomputable def c5783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5783t⟩
theorem c5783tl_closed : every (GhostNGram.checkLocal c5783M c5783S 1) c5783tl.values = true := by
  decide +kernel
theorem c5783tr_closed : every (GhostNGram.checkLocal c5783M c5783S 1) c5783tr.values = true := by
  decide +kernel
theorem c5783t_closed : every (GhostNGram.checkLocal c5783M c5783S 1) c5783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c5783tl c5783tr (by decide +kernel) c5783tl_closed c5783tr_closed
noncomputable def c5783 : VerifiedNonhalting4 := ⟨c5783M,
  GhostNGram.check_neverHalts c5783M c5783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5783t_closed)⟩
noncomputable def c5784M : Machine 4 := unpackMachine4 25160695217
noncomputable def c5784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33700dcc34f3000c0c300cc00f1
noncomputable def c5784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcfcecf343f233383f3
noncomputable def c5784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c5784tl c5784tr
noncomputable def c5784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5784t⟩
theorem c5784tl_closed : every (GhostNGram.checkLocal c5784M c5784S 1) c5784tl.values = true := by
  decide +kernel
theorem c5784tr_closed : every (GhostNGram.checkLocal c5784M c5784S 1) c5784tr.values = true := by
  decide +kernel
theorem c5784t_closed : every (GhostNGram.checkLocal c5784M c5784S 1) c5784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c5784tl c5784tr (by decide +kernel) c5784tl_closed c5784tr_closed
noncomputable def c5784 : VerifiedNonhalting4 := ⟨c5784M,
  GhostNGram.check_neverHalts c5784M c5784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5784t_closed)⟩
noncomputable def c5785M : Machine 4 := unpackMachine4 25160775217
noncomputable def c5785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f43f1c0f4ff000c0cf00fc00f1
noncomputable def c5785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcfcecff43f233383f3
noncomputable def c5785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5785tl c5785tr
noncomputable def c5785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5785t⟩
theorem c5785tl_closed : every (GhostNGram.checkLocal c5785M c5785S 1) c5785tl.values = true := by
  decide +kernel
theorem c5785tr_closed : every (GhostNGram.checkLocal c5785M c5785S 1) c5785tr.values = true := by
  decide +kernel
theorem c5785t_closed : every (GhostNGram.checkLocal c5785M c5785S 1) c5785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5785tl c5785tr (by decide +kernel) c5785tl_closed c5785tr_closed
noncomputable def c5785 : VerifiedNonhalting4 := ⟨c5785M,
  GhostNGram.check_neverHalts c5785M c5785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5785t_closed)⟩
noncomputable def c5786M : Machine 4 := unpackMachine4 25173447377
noncomputable def c5786tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x323c33f0c03c7c0c00c000c303030c
noncomputable def c5786tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc38c0ef03bff2fccbcf20fc800e
noncomputable def c5786tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5786tll c5786tlr
noncomputable def c5786trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccf33fcccc33f338fceff3bc33
noncomputable def c5786trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccffffcfc3ffcffcff
noncomputable def c5786tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c5786trl c5786trr
noncomputable def c5786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c5786tl c5786tr
noncomputable def c5786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5786t⟩
theorem c5786tll_closed : every (GhostNGram.checkLocal c5786M c5786S 1) c5786tll.values = true := by
  decide +kernel
theorem c5786tlr_closed : every (GhostNGram.checkLocal c5786M c5786S 1) c5786tlr.values = true := by
  decide +kernel
theorem c5786tl_closed : every (GhostNGram.checkLocal c5786M c5786S 1) c5786tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5786tll c5786tlr (by decide +kernel) c5786tll_closed c5786tlr_closed
theorem c5786trl_closed : every (GhostNGram.checkLocal c5786M c5786S 1) c5786trl.values = true := by
  decide +kernel
theorem c5786trr_closed : every (GhostNGram.checkLocal c5786M c5786S 1) c5786trr.values = true := by
  decide +kernel
theorem c5786tr_closed : every (GhostNGram.checkLocal c5786M c5786S 1) c5786tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c5786trl c5786trr (by decide +kernel) c5786trl_closed c5786trr_closed
theorem c5786t_closed : every (GhostNGram.checkLocal c5786M c5786S 1) c5786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c5786tl c5786tr (by decide +kernel) c5786tl_closed c5786tr_closed
noncomputable def c5786 : VerifiedNonhalting4 := ⟨c5786M,
  GhostNGram.check_neverHalts c5786M c5786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5786t_closed)⟩
noncomputable def c5787M : Machine 4 := unpackMachine4 25189447237
noncomputable def c5787tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc03330cc333300c00c30300033c0c
noncomputable def c5787tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cf1f3c40f1cf30fccff330f1
noncomputable def c5787tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c5787tll c5787tlr
noncomputable def c5787trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cff8ffefffbcfe3fcbff233f83fe
noncomputable def c5787trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff3fcfff333fc3ff
noncomputable def c5787tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c5787trl c5787trr
noncomputable def c5787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5787tl c5787tr
noncomputable def c5787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5787t⟩
theorem c5787tll_closed : every (GhostNGram.checkLocal c5787M c5787S 1) c5787tll.values = true := by
  decide +kernel
theorem c5787tlr_closed : every (GhostNGram.checkLocal c5787M c5787S 1) c5787tlr.values = true := by
  decide +kernel
theorem c5787tl_closed : every (GhostNGram.checkLocal c5787M c5787S 1) c5787tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c5787tll c5787tlr (by decide +kernel) c5787tll_closed c5787tlr_closed
theorem c5787trl_closed : every (GhostNGram.checkLocal c5787M c5787S 1) c5787trl.values = true := by
  decide +kernel
theorem c5787trr_closed : every (GhostNGram.checkLocal c5787M c5787S 1) c5787trr.values = true := by
  decide +kernel
theorem c5787tr_closed : every (GhostNGram.checkLocal c5787M c5787S 1) c5787tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c5787trl c5787trr (by decide +kernel) c5787trl_closed c5787trr_closed
theorem c5787t_closed : every (GhostNGram.checkLocal c5787M c5787S 1) c5787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5787tl c5787tr (by decide +kernel) c5787tl_closed c5787tr_closed
noncomputable def c5787 : VerifiedNonhalting4 := ⟨c5787M,
  GhostNGram.check_neverHalts c5787M c5787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5787t_closed)⟩
noncomputable def c5788M : Machine 4 := unpackMachine4 25189447337
noncomputable def c5788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcffe0fc8cfe0fcffccfc33cccf0300300030c0c3c300f1
noncomputable def c5788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5788t⟩
theorem c5788t_closed : every (GhostNGram.checkLocal c5788M c5788S 1) c5788t.values = true := by
  decide +kernel
noncomputable def c5788 : VerifiedNonhalting4 := ⟨c5788M,
  GhostNGram.check_neverHalts c5788M c5788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5788t_closed)⟩
noncomputable def c5789M : Machine 4 := unpackMachine4 25189447397
noncomputable def c5789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcf3f0fccc3f03fccfe03c43f2f330030f033f0cff30ffe
noncomputable def c5789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5789t⟩
theorem c5789t_closed : every (GhostNGram.checkLocal c5789M c5789S 1) c5789t.values = true := by
  decide +kernel
noncomputable def c5789 : VerifiedNonhalting4 := ⟨c5789M,
  GhostNGram.check_neverHalts c5789M c5789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5789t_closed)⟩
noncomputable def c5790M : Machine 4 := unpackMachine4 25189447497
noncomputable def c5790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fbc320fcbffc00c3c3cf3f00f1
noncomputable def c5790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c5790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c5790tl c5790tr
noncomputable def c5790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5790t⟩
theorem c5790tl_closed : every (GhostNGram.checkLocal c5790M c5790S 1) c5790tl.values = true := by
  decide +kernel
theorem c5790tr_closed : every (GhostNGram.checkLocal c5790M c5790S 1) c5790tr.values = true := by
  decide +kernel
theorem c5790t_closed : every (GhostNGram.checkLocal c5790M c5790S 1) c5790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c5790tl c5790tr (by decide +kernel) c5790tl_closed c5790tr_closed
noncomputable def c5790 : VerifiedNonhalting4 := ⟨c5790M,
  GhostNGram.check_neverHalts c5790M c5790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5790t_closed)⟩
noncomputable def c5791M : Machine 4 := unpackMachine4 25189447537
noncomputable def c5791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c03f0f0f3cfc
noncomputable def c5791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcffe0fc43f233f83f3
noncomputable def c5791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c5791tl c5791tr
noncomputable def c5791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5791t⟩
theorem c5791tl_closed : every (GhostNGram.checkLocal c5791M c5791S 1) c5791tl.values = true := by
  decide +kernel
theorem c5791tr_closed : every (GhostNGram.checkLocal c5791M c5791S 1) c5791tr.values = true := by
  decide +kernel
theorem c5791t_closed : every (GhostNGram.checkLocal c5791M c5791S 1) c5791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c5791tl c5791tr (by decide +kernel) c5791tl_closed c5791tr_closed
noncomputable def c5791 : VerifiedNonhalting4 := ⟨c5791M,
  GhostNGram.check_neverHalts c5791M c5791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5791t_closed)⟩
noncomputable def c5792M : Machine 4 := unpackMachine4 25189447577
noncomputable def c5792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff3ff83f333fc0f10fcbcfc00c3c3cfff0cfe
noncomputable def c5792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5792t⟩
theorem c5792t_closed : every (GhostNGram.checkLocal c5792M c5792S 1) c5792t.values = true := by
  decide +kernel
noncomputable def c5792 : VerifiedNonhalting4 := ⟨c5792M,
  GhostNGram.check_neverHalts c5792M c5792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5792t_closed)⟩
noncomputable def c5793M : Machine 4 := unpackMachine4 25189447597
noncomputable def c5793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff3ff83f333fc0f10fcbcfc00c3c3cfff0cfe
noncomputable def c5793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5793t⟩
theorem c5793t_closed : every (GhostNGram.checkLocal c5793M c5793S 1) c5793t.values = true := by
  decide +kernel
noncomputable def c5793 : VerifiedNonhalting4 := ⟨c5793M,
  GhostNGram.check_neverHalts c5793M c5793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5793t_closed)⟩
noncomputable def c5794M : Machine 4 := unpackMachine4 25205447377
noncomputable def c5794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e0cf83f10cc83f20f30fcc00c00f033300f1
noncomputable def c5794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcff333fc3fffff8cf333fbcfe3ff83f3
noncomputable def c5794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c5794tl c5794tr
noncomputable def c5794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5794t⟩
theorem c5794tl_closed : every (GhostNGram.checkLocal c5794M c5794S 1) c5794tl.values = true := by
  decide +kernel
theorem c5794tr_closed : every (GhostNGram.checkLocal c5794M c5794S 1) c5794tr.values = true := by
  decide +kernel
theorem c5794t_closed : every (GhostNGram.checkLocal c5794M c5794S 1) c5794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c5794tl c5794tr (by decide +kernel) c5794tl_closed c5794tr_closed
noncomputable def c5794 : VerifiedNonhalting4 := ⟨c5794M,
  GhostNGram.check_neverHalts c5794M c5794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5794t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
