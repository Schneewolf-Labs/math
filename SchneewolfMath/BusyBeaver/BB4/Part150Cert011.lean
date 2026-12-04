import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part150
noncomputable def c891M : Machine 4 := unpackMachine4 10301228657
noncomputable def c891tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x328101520000a06f9b8000281053205caed337cc9b0bb401b205caed337c8172bb4cdf306c2ed337c8000bac053306c2ed3372800018000000000600a928000180000a000123014cc9b0bb4
noncomputable def c891tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbe6e002f32400049b0302366e002f32699bae4dcc1be6eb93730699b800bcc9000cb93730699bb60dcc1be6ed837306f9b8003795366e000de5699b80037950028d83730400a2e4dcc1
noncomputable def c891tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682810261) c891tll c891tlr
noncomputable def c891trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x337c81726de01b205c9b7814c81726de053326c1b7b37cc1b06de01b326c1b7b37cc9b06de01b306c1b7800041b0a52000126c294800049b0a1acdde000163800041b0a1a000a05c9a9814cc1b06de
noncomputable def c891trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa66eb93619ef9bae4d8670028b93619ef9bb60d867000cb93619cd9bae4d867366ed83619c003360d8670028d83619e99b800b93f0152002e4fcd9b800b93fbe6e002e4fe99bb60d867
noncomputable def c891tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48551959) c891trl c891trr
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727862740366) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x5ca4d841b05c9ad8340058000), (unpackWindows 11 3 5 0x19be414c80d9be6f4cdcd9b8014015200180028000), c891t⟩
theorem c891tll_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tll.values = true := by
  decide +kernel
theorem c891tlr_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tlr.values = true := by
  decide +kernel
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682810261) c891tll c891tlr (by decide +kernel) c891tll_closed c891tlr_closed
theorem c891trl_closed : every (GhostNGram.checkLocal c891M c891S 2) c891trl.values = true := by
  decide +kernel
theorem c891trr_closed : every (GhostNGram.checkLocal c891M c891S 2) c891trr.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48551959) c891trl c891trr (by decide +kernel) c891trl_closed c891trr_closed
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 2) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727862740366) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 10301868657
noncomputable def c892tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f0ffcc3f0f0ff3c3fc30000c3f030030c3f330
noncomputable def c892tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f4ff31003c4fc310c0f03c3c3c0c4f331
noncomputable def c892tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c892tll c892tlr
noncomputable def c892trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3e0ccfbf33e0fcfbf03e3cff4fffd00c0bfc3e
noncomputable def c892trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cfccf3cf3cf0cfff3fbf3feffff80ccf
noncomputable def c892tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c892trl c892trr
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c892t⟩
theorem c892tll_closed : every (GhostNGram.checkLocal c892M c892S 2) c892tll.values = true := by
  decide +kernel
theorem c892tlr_closed : every (GhostNGram.checkLocal c892M c892S 2) c892tlr.values = true := by
  decide +kernel
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 2) c892tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c892tll c892tlr (by decide +kernel) c892tll_closed c892tlr_closed
theorem c892trl_closed : every (GhostNGram.checkLocal c892M c892S 2) c892trl.values = true := by
  decide +kernel
theorem c892trr_closed : every (GhostNGram.checkLocal c892M c892S 2) c892trr.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 2) c892tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c892trl c892trr (by decide +kernel) c892trl_closed c892trr_closed
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 2) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 10302028657
noncomputable def c893t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c33c0ccffc0f80cfd00c08333e003c4f031030c43330000c3f0300c0f0f0fd
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c893t⟩
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 2) c893t.values = true := by
  decide +kernel
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 10302188657
noncomputable def c894tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c894tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3fd003c4f0fd3f3f4f3310f0f0f0313f0c4ff31
noncomputable def c894tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c894tll c894tlr
noncomputable def c894trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3e0ccfbf33e0fcfbf03e000080c0200c0bfc3e
noncomputable def c894trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cfccf3cf3cf0cfff3fbf3feffff80ccf
noncomputable def c894tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c894trl c894trr
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c894t⟩
theorem c894tll_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tll.values = true := by
  decide +kernel
theorem c894tlr_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tlr.values = true := by
  decide +kernel
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c894tll c894tlr (by decide +kernel) c894tll_closed c894tlr_closed
theorem c894trl_closed : every (GhostNGram.checkLocal c894M c894S 2) c894trl.values = true := by
  decide +kernel
theorem c894trr_closed : every (GhostNGram.checkLocal c894M c894S 2) c894trr.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c894trl c894trr (by decide +kernel) c894trl_closed c894trr_closed
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 2) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 10302668657
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff40ffd3c0c400f13c3f433f00ffc030f0000c3f0300f3c0303c
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf03f3c3ffe3c33c0ccf0c3f83cfe03ccbf03e0ccf833fe
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 2) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 10303628657
noncomputable def c896tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb5c8172bb4cdf205caed0b5cc9b0bb42d7306c2ed337cc1b0bb4cdf326c2ed0002c1b0a9c000b26c2a73372800018000000000600a928000180000a000123337c8000bac
noncomputable def c896tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xae6eb937306f9bae4dcc1ae6ed837306f9bb60dcc1016ab937306b9b8003795be6e000de540003607281be6e0000a0400000032810152000de5405ab60dcc1
noncomputable def c896tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796673) c896tll c896tlr
noncomputable def c896trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2d7326c1b7b37cc9b06de000b26c1b58b5cc1b06decdf306c1b7b377800058e000a05c9a9800049b0382be6e002f32400041b03822a5e0001638002c1b06d6
noncomputable def c896trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xae6eb93619ef9bae4d867ae6ed83619ef9bb60d867016ab93619eb9b800b93fbe6e002e4fc0002e4d817cdf205c9b78000360d8170152002e4fc05ab60d867
noncomputable def c896tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780746041054) c896trl c896trr
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2996679261385) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x5ca4d841b05c9ad8340058000), (unpackWindows 8 3 5 0xcdf25ae6f9bd737016a02a40028000), c896t⟩
theorem c896tll_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tll.values = true := by
  decide +kernel
theorem c896tlr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tlr.values = true := by
  decide +kernel
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796673) c896tll c896tlr (by decide +kernel) c896tll_closed c896tlr_closed
theorem c896trl_closed : every (GhostNGram.checkLocal c896M c896S 2) c896trl.values = true := by
  decide +kernel
theorem c896trr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896trr.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780746041054) c896trl c896trr (by decide +kernel) c896trl_closed c896trr_closed
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 2) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2996679261385) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 10303788657
noncomputable def c897t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c33c0ccffc0f803f203fc8333e00cc800f13c3f4303c000c3f0303c0c40cf2
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c897t⟩
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 2) c897t.values = true := by
  decide +kernel
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 11644908657
noncomputable def c898tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f0ffcc3f0f0ff3c3fc30000c3f030030c3f330
noncomputable def c898tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f4ff31003c4fc310c0f03c3c3c0c4f331
noncomputable def c898tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c898tll c898tlr
noncomputable def c898trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3feffcfbf0feff3fbfc3e3cff4fffdfc0fbf33e
noncomputable def c898trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cfccf3cf3c3f0f0000c0c0f0cc3cf0cf
noncomputable def c898tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262142) c898trl c898trr
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c898t⟩
theorem c898tll_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tll.values = true := by
  decide +kernel
theorem c898tlr_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tlr.values = true := by
  decide +kernel
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c898tll c898tlr (by decide +kernel) c898tll_closed c898tlr_closed
theorem c898trl_closed : every (GhostNGram.checkLocal c898M c898S 2) c898trl.values = true := by
  decide +kernel
theorem c898trr_closed : every (GhostNGram.checkLocal c898M c898S 2) c898trr.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262142) c898trl c898trr (by decide +kernel) c898trl_closed c898trr_closed
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 2) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 11708908657
noncomputable def c899tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x375dc172aac05b705caab375d8172aacdd772642ab016dc990aac05b605caab375d8000aacdd770642ab3752800018000000000600a928000180000a000123016dc190aac
noncomputable def c899tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b705cb2c006dc972cb005b605cb2c006dc172cb0dd7705cb2c016dc990cb001b605cb2c016dc190cb005b725caab375dc190cb0dd7726432c375d8172cb0
noncomputable def c899tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3804746951340) c899tlll c899tllr
noncomputable def c899tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcb933706bbaae4cdc1aeeac833706dbab20cdc1002cc8337040548003795aeea000de56bba800028105b725cb2c005480002810000000ca06dba8003795
noncomputable def c899tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb6eac865fb400b32197edb6eab92f72400b2e4bdc9aeeac865fb6dbab20bdc9002cc82f726dba800bdc9002cb933706bba800bdc9aeeac82f726bbaae4bdc9
noncomputable def c899tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3142488214977) c899tlrl c899tlrr
noncomputable def c899tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3804746951856) c899tll c899tlr
noncomputable def c899trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16781725e6019f05c979806781725e6dd5f2641798167c9905e6dd5e05c979b757800058edd5f064179800b2e597edaeeab965fb6dbaae597ed2a5e0001638167c1905e6
noncomputable def c899trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb6ea002e4febbab20b93f000a05c989c054800b93faeea002e4fc00049903030000b93205f757c9725e6059f05c9798067c9725e6059f25c97980004972b1b
noncomputable def c899trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3803127948774) c899trll c899trlr
noncomputable def c899trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b605c995f75dc172657dd77264195c16dc990657dd7605c995c00b2e4b93fdd77064195ebbaae4b93f002cc82e4fc0032e4b93fb6eab92e4fc16dc190657
noncomputable def c899trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb6eab9321bc00b2e4c86fb6eac8321bc00b320c86faeeab9321bc0004172b5b000125cad6c0004190b5bdd7725c995c16dc97265700012642d6ebbab20c86f
noncomputable def c899trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98181785175) c899trrl c899trrr
noncomputable def c899tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3142492141887) c899trl c899trr
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 853907437) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x125ca0b9017293210641726320c5c96c82c0058000), (unpackWindows 9 3 5 0x2dbdd76005adbad775015200180028000), c899t⟩
theorem c899tlll_closed : every (GhostNGram.checkLocal c899M c899S 2) c899tlll.values = true := by
  decide +kernel
theorem c899tllr_closed : every (GhostNGram.checkLocal c899M c899S 2) c899tllr.values = true := by
  decide +kernel
theorem c899tll_closed : every (GhostNGram.checkLocal c899M c899S 2) c899tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3804746951340) c899tlll c899tllr (by decide +kernel) c899tlll_closed c899tllr_closed
theorem c899tlrl_closed : every (GhostNGram.checkLocal c899M c899S 2) c899tlrl.values = true := by
  decide +kernel
theorem c899tlrr_closed : every (GhostNGram.checkLocal c899M c899S 2) c899tlrr.values = true := by
  decide +kernel
theorem c899tlr_closed : every (GhostNGram.checkLocal c899M c899S 2) c899tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3142488214977) c899tlrl c899tlrr (by decide +kernel) c899tlrl_closed c899tlrr_closed
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 2) c899tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3804746951856) c899tll c899tlr (by decide +kernel) c899tll_closed c899tlr_closed
theorem c899trll_closed : every (GhostNGram.checkLocal c899M c899S 2) c899trll.values = true := by
  decide +kernel
theorem c899trlr_closed : every (GhostNGram.checkLocal c899M c899S 2) c899trlr.values = true := by
  decide +kernel
theorem c899trl_closed : every (GhostNGram.checkLocal c899M c899S 2) c899trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3803127948774) c899trll c899trlr (by decide +kernel) c899trll_closed c899trlr_closed
theorem c899trrl_closed : every (GhostNGram.checkLocal c899M c899S 2) c899trrl.values = true := by
  decide +kernel
theorem c899trrr_closed : every (GhostNGram.checkLocal c899M c899S 2) c899trrr.values = true := by
  decide +kernel
theorem c899trr_closed : every (GhostNGram.checkLocal c899M c899S 2) c899trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98181785175) c899trrl c899trrr (by decide +kernel) c899trrl_closed c899trrr_closed
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 2) c899tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3142492141887) c899trl c899trr (by decide +kernel) c899trl_closed c899trr_closed
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 2) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 853907437) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 11964908657
noncomputable def c900tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c900tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3f400f13c3f4f3310f0f0f0313f0c4ff31
noncomputable def c900tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c900tll c900tlr
noncomputable def c900trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcffbf0feff3fbf33e3fff7f03eff0fbff3e
noncomputable def c900trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cfccf3cf3c3f0f0000c0c0f0cc3cf0cf
noncomputable def c900tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262142) c900trl c900trr
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c900t⟩
theorem c900tll_closed : every (GhostNGram.checkLocal c900M c900S 2) c900tll.values = true := by
  decide +kernel
theorem c900tlr_closed : every (GhostNGram.checkLocal c900M c900S 2) c900tlr.values = true := by
  decide +kernel
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 2) c900tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c900tll c900tlr (by decide +kernel) c900tll_closed c900tlr_closed
theorem c900trl_closed : every (GhostNGram.checkLocal c900M c900S 2) c900trl.values = true := by
  decide +kernel
theorem c900trr_closed : every (GhostNGram.checkLocal c900M c900S 2) c900trr.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 2) c900tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262142) c900trl c900trr (by decide +kernel) c900trl_closed c900trr_closed
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 2) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 12028908657
noncomputable def c901tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3c3f3f00fcc3ff30fc3c3fc300ccc3f030000c030300f0c3f330
noncomputable def c901tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f40cfd3fcc400f1003f40c313f0c400310c0f03c3c3c0c4f331
noncomputable def c901tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c901tll c901tlr
noncomputable def c901trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3fbfcfefccf83f3effcf83c3eff0f8303e3cff4fffdfc0f8333e
noncomputable def c901trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf3c33c0ccf3f33c330f0fc3c0303ffff800030303c00cf
noncomputable def c901tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c901trl c901trr
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c901t⟩
theorem c901tll_closed : every (GhostNGram.checkLocal c901M c901S 2) c901tll.values = true := by
  decide +kernel
theorem c901tlr_closed : every (GhostNGram.checkLocal c901M c901S 2) c901tlr.values = true := by
  decide +kernel
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 2) c901tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c901tll c901tlr (by decide +kernel) c901tll_closed c901tlr_closed
theorem c901trl_closed : every (GhostNGram.checkLocal c901M c901S 2) c901trl.values = true := by
  decide +kernel
theorem c901trr_closed : every (GhostNGram.checkLocal c901M c901S 2) c901trr.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 2) c901tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c901trl c901trr (by decide +kernel) c901trl_closed c901trr_closed
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 2) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 12348908657
noncomputable def c902tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ffc0f3f0fcfc0fcf03c3c3f0f0ff3c0ff303ccc3f3303f0c000303c0c3f030ff0c3ff30
noncomputable def c902tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff43cfd3f3f430fd3fcc400f13c3f4f3313f0c433313c0c4303c0f0f030310f0c43f31
noncomputable def c902tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c902tll c902tlr
noncomputable def c902trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcffbfcfe3cffbf0feffcf8f0fe3f3fbf33eff0f8f33efc0f83ffd3fff4f03e3f0f8ff3e
noncomputable def c902trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cf3cf0ff3cfccf3c33c3ccf0cf3c3f0f0cc3c0f0f0303ffffe000cc0c3300c3c30cf
noncomputable def c902tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65534) c902trl c902trr
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c902t⟩
theorem c902tll_closed : every (GhostNGram.checkLocal c902M c902S 2) c902tll.values = true := by
  decide +kernel
theorem c902tlr_closed : every (GhostNGram.checkLocal c902M c902S 2) c902tlr.values = true := by
  decide +kernel
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 2) c902tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c902tll c902tlr (by decide +kernel) c902tll_closed c902tlr_closed
theorem c902trl_closed : every (GhostNGram.checkLocal c902M c902S 2) c902trl.values = true := by
  decide +kernel
theorem c902trr_closed : every (GhostNGram.checkLocal c902M c902S 2) c902trr.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 2) c902tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65534) c902trl c902trr (by decide +kernel) c902trl_closed c902trr_closed
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 2) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 12668908657
noncomputable def c903tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c903tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3f400f13c3f4f3310f0f0f0313f0c4ff31
noncomputable def c903tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c903tll c903tlr
noncomputable def c903trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcffbf0feff3fbf33e3fff7f03eff0fbff3e
noncomputable def c903trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cfccf3cf3c3f0f000cc0c0f0cc3cf0cf
noncomputable def c903tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262142) c903trl c903trr
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c903t⟩
theorem c903tll_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tll.values = true := by
  decide +kernel
theorem c903tlr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tlr.values = true := by
  decide +kernel
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c903tll c903tlr (by decide +kernel) c903tll_closed c903tlr_closed
theorem c903trl_closed : every (GhostNGram.checkLocal c903M c903S 2) c903trl.values = true := by
  decide +kernel
theorem c903trr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903trr.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262142) c903trl c903trr (by decide +kernel) c903trl_closed c903trr_closed
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 2) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 15422188657
noncomputable def c904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30fbcfdf00bc3ef0f40f130f4c3c00c3c30f0c4cfd
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c904t⟩
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  decide +kernel
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 15423788657
noncomputable def c905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c3100c3c3030f00f1
noncomputable def c905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0f8cfef3fbcff
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c905t⟩
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tl.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tr.values = true := by
  decide +kernel
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 18492908657
noncomputable def c906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30ffc3ef00fc3ff3f40f133f4c3c00c3c30f0c4c3e
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c906t⟩
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  decide +kernel
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 19132908657
noncomputable def c907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f8cfdf3f7c3100c3c3030f00f1
noncomputable def c907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3fbc33f0ffcff
noncomputable def c907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c907tl c907tr
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c907t⟩
theorem c907tl_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tl.values = true := by
  decide +kernel
theorem c907tr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tr.values = true := by
  decide +kernel
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c907tl c907tr (by decide +kernel) c907tl_closed c907tr_closed
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 20540908657
noncomputable def c908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffcfd03c4cfdf0f8ffcfff0c3c00c3c300ff3c31
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c908t⟩
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  decide +kernel
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 21820908657
noncomputable def c909tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfff4fffd3cff4f0fd0cff40ffd003c43ffc3c0c4303c000c3f0300cff00ff1
noncomputable def c909tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfffcffff3cffcf0ff0cffc0fff3fffbf3fe0fff833fe3c3fbf0fe3cffbfffe
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c909t⟩
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tl.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tr.values = true := by
  decide +kernel
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 2) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 23101228657
noncomputable def c910t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ffcf0ff00ffc33fefc0f830fe0fff80ffd3c3f403fd3c0c40030fc0c0303c003c40fc2
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c910t⟩
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 2) c910t.values = true := by
  decide +kernel
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 23101548657
noncomputable def c911t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc0ffffc0f833fe3c3fc00f13c3f4303c000c3f0303c0c40fc2
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c911t⟩
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 2) c911t.values = true := by
  decide +kernel
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 23101868657
noncomputable def c912tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1130ca0405480037952a6bb9b731005480002810000000ca04002b62648c2a6ad8b7310000362618000000000600a928000180000a0001230a9aae6dcc4
noncomputable def c912tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa97800058e000b36c5a9935cef73bb5000116c4c080004db13024d7205ceed535caf73bb5015336c6a6535cc5b1bb54d7336c6ed535cb773bb5
noncomputable def c912tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22755875481) c912tll c912tlr
noncomputable def c912trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b9bef7bdce2a6abdcdb9ab9bcdbbdceae6ebdef73ab9bb77bdceae6e002f73ab9b817bdceae6ed8b771ab9bae6ddc6ae6fb9b771ab9bc5bbdce
noncomputable def c912trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x135cb77b9df4d73bdee77d35cc5bb9df4d7336ee77d35caf7b9df0152002e6fc054ee6d8d72a6bbdcdb98000362d8970000b9b625d35c817b9df
noncomputable def c912tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728726189798) c912trl c912trr
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672609958) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x37bdb77b5ef736ee2dd817bdee6ddcd7b981739b6316c7736ae6d6c5a002db130000), (unpackWindows 5 3 5 0x26b92a6a02a40028000), c912t⟩
theorem c912tll_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tll.values = true := by
  decide +kernel
theorem c912tlr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tlr.values = true := by
  decide +kernel
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22755875481) c912tll c912tlr (by decide +kernel) c912tll_closed c912tlr_closed
theorem c912trl_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trl.values = true := by
  decide +kernel
theorem c912trr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trr.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728726189798) c912trl c912trr (by decide +kernel) c912trl_closed c912trr_closed
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 2) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672609958) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 23102028657
noncomputable def c913t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ffc3ffe3c3fff03e03ff40fc20cff800f13c0c40f310ffc00030fc0c033f00c0f0f0fd
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c913t⟩
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 2) c913t.values = true := by
  decide +kernel
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 23102188657
noncomputable def c914tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfffd3c3f4fcfd3fcc4f0313f0c400f10c0f3f3f0fffc3fc30000c3f030ffcc03c3c
noncomputable def c914tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffcffff3c3fc3ffeffff8fcff0cffbfc3effcf80fc2030080f02fc0fbf3fe
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c914t⟩
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 2) c914tl.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 2) c914tr.values = true := by
  decide +kernel
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 2) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 23102668657
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fff400f13c3f4f3fd0cff03ffc000c3f0300c0f0f031
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf0ff3cffc0ffffcff83ffefc0fbf0fe0cffbfffe
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 2) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 23102988657
noncomputable def c916t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fc0ffffc0f833fe0fff800f13c3f4303c000c3f0303c0c40ff2
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c916t⟩
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 2) c916t.values = true := by
  decide +kernel
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 23103468657
noncomputable def c917tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fd3cff4f031003c40ff10c0f033fc000c3f03003fc03ffc
noncomputable def c917tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffffffe3c3fcf3ff0cffbf3fe03fcbf03efc3f83ffe
noncomputable def c917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c917tl c917tr
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c917t⟩
theorem c917tl_closed : every (GhostNGram.checkLocal c917M c917S 2) c917tl.values = true := by
  decide +kernel
theorem c917tr_closed : every (GhostNGram.checkLocal c917M c917S 2) c917tr.values = true := by
  decide +kernel
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 2) c917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c917tl c917tr (by decide +kernel) c917tl_closed c917tr_closed
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 23103628657
noncomputable def c918tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fd3fff400f103fc4f0fd0cff03ffc000c3f0300c0f0f031
noncomputable def c918tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf0ff3cffc0ffffcff83ffefc0fbf0fe0cffbfffe
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c918t⟩
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 2) c918tl.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 2) c918tr.values = true := by
  decide +kernel
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 2) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 23103788657
noncomputable def c919t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0ff03ffc0ff2fc0f833fe3c0c400f1000c3f0300c0f0f0fd
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c919t⟩
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 2) c919t.values = true := by
  decide +kernel
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 24444908657
noncomputable def c920tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fd0fff400f10c3f4f0fd00ff00ffc000c3f0300c0f0f031
noncomputable def c920tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff0fffcf0ff00ffc33ff3fff80fc3fc0f8f0fe3cff830ff
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c920t⟩
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tl.values = true := by
  decide +kernel
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tr.values = true := by
  decide +kernel
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 2) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 24508908657
noncomputable def c921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8cfdf3f43fdf0c40f100c3c3030f00fd
noncomputable def c921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff33f8ffe0f0ccff
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c921t⟩
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tl.values = true := by
  decide +kernel
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tr.values = true := by
  decide +kernel
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 24764908657
noncomputable def c922tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1130ca0405480037952a6bb9b6f1005480002810000000ca04002b62648c2a6ad8b6f10000362618000000000600a928000180000a0001230a9aae6dbc4
noncomputable def c922tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b7cae6ddc6adf3b9b771935bef73cb52a5e000163ab7cb62ddc64d6e05cf2d535baf73cb5015336c6a6535bc5b1cb54d6f36c72d535bb773cb5
noncomputable def c922tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22755875481) c922tll c922tlr
noncomputable def c922trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2e6d897000b36c5a9c00045b1303000136c4c0c000362d897adf2bdef73ab7cb77bdceadf205ef73ab7cc5bbdceadf336ef73ab7cef7bdce
noncomputable def c922trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x135bb77b9e74d6fbdee79d35bc5bb9e74d6f36ee79d35baf7b9e72a6addcdb7ca9aef736df0152002e6fc054ee6d8d72a6abdcdb7d35b817b9e7
noncomputable def c922tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672609959) c922trl c922trr
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2988357762510) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x37bdb77b5ef736ee2dd817bdee6ddcd7b981739b6316c7736ae6d6c5a002db130000), (unpackWindows 5 3 5 0x26b72a6a02a40028000), c922t⟩
theorem c922tll_closed : every (GhostNGram.checkLocal c922M c922S 2) c922tll.values = true := by
  decide +kernel
theorem c922tlr_closed : every (GhostNGram.checkLocal c922M c922S 2) c922tlr.values = true := by
  decide +kernel
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 2) c922tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22755875481) c922tll c922tlr (by decide +kernel) c922tll_closed c922tlr_closed
theorem c922trl_closed : every (GhostNGram.checkLocal c922M c922S 2) c922trl.values = true := by
  decide +kernel
theorem c922trr_closed : every (GhostNGram.checkLocal c922M c922S 2) c922trr.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 2) c922tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672609959) c922trl c922trr (by decide +kernel) c922trl_closed c922trr_closed
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 2) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2988357762510) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 24828908657
noncomputable def c923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f433103c4cfd3fc0c3c00c3c3033c3c31
noncomputable def c923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc3c3f0f8cfe3ff8cff
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c923t⟩
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tl.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tr.values = true := by
  decide +kernel
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 25084908657
noncomputable def c924tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fff400f13c3f4f3fd0cff03ffc000c3f0300c0f0f031
noncomputable def c924tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf3ff03ffc3fff03fccf0fffc3fbf3feffff833ff
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c924t⟩
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tl.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tr.values = true := by
  decide +kernel
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 2) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 25148908657
noncomputable def c925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f7c3100c3c3030f00f1
noncomputable def c925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3fbffe0fcfcff
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c925t⟩
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tl.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tr.values = true := by
  decide +kernel
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 25404908657
noncomputable def c926tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fd3cff4f031003c40ff10c0f033fc000c3f03003fc03ffc
noncomputable def c926tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff3fffc33ff3cffc0fffffff80ff3fc0fbf0fefcff8f0ff
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c926t⟩
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tl.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tr.values = true := by
  decide +kernel
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 2) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 25468908657
noncomputable def c927tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fd3fff400f103fc4f0fd0cff03ffc000c3f0300c0f0f031
noncomputable def c927tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf3ff03ffc3fff03fccf0fffc3fbf3feffff833ff
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c927t⟩
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tl.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tr.values = true := by
  decide +kernel
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 2) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 3348657
noncomputable def c928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1c3f0c31f0c4c3c00c3c3000f00fc
noncomputable def c928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fce0f3b3ce3f380ce30f4cfdf3f70ce
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c928t⟩
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tl.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tr.values = true := by
  decide +kernel
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 3847188657
noncomputable def c929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f40f1c3c40fd30f003100c0c30f0c3c31
noncomputable def c929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33f3ce3f3bfceff0800e0f0b3c23f083ce
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c929t⟩
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  decide +kernel
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 16647188657
noncomputable def c930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f40f1c3c40fd30f303100c0c30f0c3c31
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff3ce3f3bfceff08c0e0f0b3c23f083ce
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c930t⟩
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 1287988657
noncomputable def c931t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ce03c3cf0fd03fc4c0fd0cf0833fc3c0c403f0000c3f0300c0f000f1
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c931t⟩
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 2) c931t.values = true := by
  decide +kernel
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 2567988657
noncomputable def c932tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f400f100fc430fc000c3f0300c0f0f031
noncomputable def c932tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c33ce00c3c33c2303f4f0fd0c30830ce
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c932t⟩
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 2) c932tl.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 2) c932tr.values = true := by
  decide +kernel
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 2) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 7687988657
noncomputable def c933tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0c4ff310c0f03c3c3c0c7ff30fcfc00c30000c3f030ff0c3fff0
noncomputable def c933tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff380f0f0cf083fc20cf38c3fd33ff4ccfd303f4f0fd3f3f4fffd
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c933t⟩
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 2) c933tl.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 2) c933tr.values = true := by
  decide +kernel
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 2) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 15367988657
noncomputable def c934tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1fc3f0f031fc0c7f03c000c3f0300c0f0f0fc
noncomputable def c934tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f7f03d303f7f3f1fc3c433f13cfc7c03d
noncomputable def c934tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c934tll c934tlr
noncomputable def c934trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cefcf08f0cefc33833c2fc3f4f0c2fc308f3c2
noncomputable def c934trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcfc3f3f3fcfff33ffcf38333f3ccfc0f3f
noncomputable def c934tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c934trl c934trr
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c934t⟩
theorem c934tll_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tll.values = true := by
  decide +kernel
theorem c934tlr_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tlr.values = true := by
  decide +kernel
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c934tll c934tlr (by decide +kernel) c934tll_closed c934tlr_closed
theorem c934trl_closed : every (GhostNGram.checkLocal c934M c934S 2) c934trl.values = true := by
  decide +kernel
theorem c934trr_closed : every (GhostNGram.checkLocal c934M c934S 2) c934trr.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c934trl c934trr (by decide +kernel) c934trl_closed c934trr_closed
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 2) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 16647988657
noncomputable def c935t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfcf0fd0cf0833ce3c0c400f1000c3f0300c0f0c0fd
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c935t⟩
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 2) c935t.values = true := by
  decide +kernel
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 20487988657
noncomputable def c936tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33d3ccf4c03d003c403f13c0f430fc0f3f00cf0000c3f0300c0f0f031
noncomputable def c936tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc0f3f0c3383cce0cf3830c20f308f0fd3fcf4c0fd333f433c2
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c936t⟩
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tl.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tr.values = true := by
  decide +kernel
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 2) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 3848788657
noncomputable def c937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f40f1c3c40fd30f003100c0c30f0c3c31
noncomputable def c937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f3ce3f3bfceffcb00e0fcb3f23fc83ce
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c937t⟩
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tl.values = true := by
  decide +kernel
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tr.values = true := by
  decide +kernel
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 16648788657
noncomputable def c938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f40f1c3c40fd30f303100c0c30f0c3c31
noncomputable def c938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff3ce3f3bfceffcbc0e0fcb3f23fc83ce
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c938t⟩
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tl.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tr.values = true := by
  decide +kernel
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 7689588657
noncomputable def c939tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3fc3fff3f0fcffcf0f0fc3cff00f3c0fcf00f30000c3f0300c0f0ff3c
noncomputable def c939tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fdf03f7c03d3ffc7fff1fc0f4f3f1fcfc40cf13c0c400f10cfc43ff1
noncomputable def c939tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c939tll c939tlr
noncomputable def c939trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff23c33bf3f20cfc8f3f23ffcbfffd3c3cbf3fdfc3f7c3fdf3ff7f0f2
noncomputable def c939trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff3fffcffcf3c0fcf0ff3fffce0cf3ff3ce0cf38f3ce3ff38f3cf
noncomputable def c939tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c939trl c939trr
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c939t⟩
theorem c939tll_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tll.values = true := by
  decide +kernel
theorem c939tlr_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tlr.values = true := by
  decide +kernel
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c939tll c939tlr (by decide +kernel) c939tll_closed c939tlr_closed
theorem c939trl_closed : every (GhostNGram.checkLocal c939M c939S 2) c939trl.values = true := by
  decide +kernel
theorem c939trr_closed : every (GhostNGram.checkLocal c939M c939S 2) c939trr.values = true := by
  decide +kernel
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c939trl c939trr (by decide +kernel) c939trl_closed c939trr_closed
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 2) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 14089588657
noncomputable def c940t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ce03ffcc0fd3c3f433f20cff0f031000c3f0300c0f000f1
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c940t⟩
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 2) c940t.values = true := by
  decide +kernel
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 16649588657
noncomputable def c941t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcf0fd0cfc833ce3c0c400f1000c3f0300c0f0c0fd
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c941t⟩
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 2) c941t.values = true := by
  decide +kernel
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 20489588657
noncomputable def c942tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f4f031003c40ff10c0f033fc000c3f03003fc03ffc
noncomputable def c942tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0ffc833ce0ff38fffd30ff4f3fd33ff433f2
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c942t⟩
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 2) c942tl.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 2) c942tr.values = true := by
  decide +kernel
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 2) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 21769588657
noncomputable def c943tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd3c0c400f103fc433fc000c3f0300c0f03ffc
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0ffc833ce0ff38fffd30ff4f3fd33ff433f2
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c943t⟩
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 2) c943tl.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 2) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 2) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 74388657
noncomputable def c944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f7c3100c3c3030f00f1
noncomputable def c944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfceff383ce00380cec33b3ce
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c944t⟩
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tl.values = true := by
  decide +kernel
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tr.values = true := by
  decide +kernel
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 202388657
noncomputable def c945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f7c3100c3c3030f00f1
noncomputable def c945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfceff383ce00380cec33b3ce
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c945t⟩
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tl.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tr.values = true := by
  decide +kernel
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 266388657
noncomputable def c946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f7c3100c3c3030f00f1
noncomputable def c946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfceff383ce00380cec33b3ce
noncomputable def c946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c946tl c946tr
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c946t⟩
theorem c946tl_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tl.values = true := by
  decide +kernel
theorem c946tr_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tr.values = true := by
  decide +kernel
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c946tl c946tr (by decide +kernel) c946tl_closed c946tr_closed
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 394388657
noncomputable def c947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf130f3c3c00c3030f0c3c31
noncomputable def c947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ce3f3bfce033b0cef3f400200383ce
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c947t⟩
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tl.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tr.values = true := by
  decide +kernel
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 522388657
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3c4cfdf3f7c3100c3c3030f00f1
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfceff383ce00380cec33b3ce
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 778388657
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4c3100c3c3030f3c31
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfceff383ce00380cec33b3ce
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 842388657
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3c4cfdf3f7c3100c3c3030f00f1
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333f3bfce00cc3ce00380cec33b3ce
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 906388657
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3c4cfdf3f7c3100c3c3030f00f1
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33ff3803330cf3ce033b0ce0f38fce
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 1034388657
noncomputable def c952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f1f3f0c3c33f00f000c3c30c3c3c31
noncomputable def c952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff38033cf3bcce0f38fcec33b00e033800233f7cfd0038cce
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c952t⟩
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tl.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tr.values = true := by
  decide +kernel
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 1098388657
noncomputable def c953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f7c3100c3c3030f00f1
noncomputable def c953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfceff383ce00380cec33b3ce
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c953t⟩
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tl.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tr.values = true := by
  decide +kernel
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 75188657
noncomputable def c954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3c4cfdf3f7c3100c3c3030f00f1
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00ffce000f3ce033b0ce0f38fce
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c954t⟩
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tl.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 139188657
noncomputable def c955tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf031cc3f00031c00c4303c000c03030fc0c030fc
noncomputable def c955tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x2003f700fd3c3f4c3f1c03c403f1c0fc4f03d
noncomputable def c955tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c955tll c955tlr
noncomputable def c955trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ce3033830cecc33b000e00f0b03c230f08c00e
noncomputable def c955trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc0ccf030fc0c0f030000f00033000f0f03
noncomputable def c955tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c955trl c955trr
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c955t⟩
theorem c955tll_closed : every (GhostNGram.checkLocal c955M c955S 2) c955tll.values = true := by
  decide +kernel
theorem c955tlr_closed : every (GhostNGram.checkLocal c955M c955S 2) c955tlr.values = true := by
  decide +kernel
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 2) c955tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c955tll c955tlr (by decide +kernel) c955tll_closed c955tlr_closed
theorem c955trl_closed : every (GhostNGram.checkLocal c955M c955S 2) c955trl.values = true := by
  decide +kernel
theorem c955trr_closed : every (GhostNGram.checkLocal c955M c955S 2) c955trr.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 2) c955tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c955trl c955trr (by decide +kernel) c955trl_closed c955trr_closed
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 2) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 203188657
noncomputable def c956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3c4cfdf3f7c3100c3c3030f00f1
noncomputable def c956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00ffce000f3ce033b0ce0f38fce
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c956t⟩
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tl.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tr.values = true := by
  decide +kernel
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 267188657
noncomputable def c957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3c4cfdf3f7c3100c3c3030f00f1
noncomputable def c957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00ffce000f3ce033b0ce0f38fce
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c957t⟩
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tl.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tr.values = true := by
  decide +kernel
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 395188657
noncomputable def c958tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0f1c03c4c0f1fc0c7f03c3c0c400f1cc0f3f0300c0f0c030000c30030f00c0f03c
noncomputable def c958tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30003fcf380003ccf3bc0ce0cf38f3cec003bf0fd0000bf0f1cc3c4f0f13c3f4c0ce
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c958t⟩
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tl.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tr.values = true := by
  decide +kernel
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 2) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 523188657
noncomputable def c959tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16d60c09d46000030200008320c0800060c830201560000a04000000328100000000600ab28000180000a00016300558003895
noncomputable def c959tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x18b6b12c0006b064032ba8001b0cc0029b16c3b015c0362d480091b16d6200018b62458002807172e015c000e9180001906403
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 750008665614) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x18b6adac00d8362d83210646b06320c00180018000), (unpackWindows 5 3 5 0x15d4015c02ac0028000), c959t⟩
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 2) c959tl.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 2) c959tr.values = true := by
  decide +kernel
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 2) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 750008665614) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part150
