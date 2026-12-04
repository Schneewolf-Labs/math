import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part045
noncomputable def c227M : Machine 4 := unpackMachine4 4866348587
noncomputable def c227tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33000cc0c3300ccc0cc300f0c00000030000c303f0c0
noncomputable def c227tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333330cc033330ccc30333c0cccf300fcc0ff30030cc
noncomputable def c227tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15552) c227tlll c227tllr
noncomputable def c227tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cc40331c0cc4c331ff33000310f3333ccc3f3330031
noncomputable def c227tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf7033d30cf7c33d000f7003dcccc4f331fccc4033d
noncomputable def c227tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c227tlrl c227tlrr
noncomputable def c227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249036) c227tll c227tlr
noncomputable def c227trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cb00f2303cbc0f2f00c830323ccf7f33d300c800f2
noncomputable def c227trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c83cf2cf3c8fcf2c33c8ccf23c3cbf0f2033cbccf2
noncomputable def c227trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c227trll c227trlr
noncomputable def c227trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03f33333cccff33330ccfc3333c0cc0333c0ccc3333
noncomputable def c227trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc3c330fccc3cf30fc0c3cc30f3c03ff00f00c3fc30f
noncomputable def c227trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208911) c227trrl c227trrr
noncomputable def c227tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c227trl c227trr
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209725) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c227t⟩
theorem c227tlll_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tlll.values = true := by
  decide +kernel
theorem c227tllr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tllr.values = true := by
  decide +kernel
theorem c227tll_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15552) c227tlll c227tllr (by decide +kernel) c227tlll_closed c227tllr_closed
theorem c227tlrl_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tlrl.values = true := by
  decide +kernel
theorem c227tlrr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tlrr.values = true := by
  decide +kernel
theorem c227tlr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c227tlrl c227tlrr (by decide +kernel) c227tlrl_closed c227tlrr_closed
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249036) c227tll c227tlr (by decide +kernel) c227tll_closed c227tlr_closed
theorem c227trll_closed : every (GhostNGram.checkLocal c227M c227S 2) c227trll.values = true := by
  decide +kernel
theorem c227trlr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227trlr.values = true := by
  decide +kernel
theorem c227trl_closed : every (GhostNGram.checkLocal c227M c227S 2) c227trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c227trll c227trlr (by decide +kernel) c227trll_closed c227trlr_closed
theorem c227trrl_closed : every (GhostNGram.checkLocal c227M c227S 2) c227trrl.values = true := by
  decide +kernel
theorem c227trrr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227trrr.values = true := by
  decide +kernel
theorem c227trr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208911) c227trrl c227trrr (by decide +kernel) c227trrl_closed c227trrr_closed
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c227trl c227trr (by decide +kernel) c227trl_closed c227trr_closed
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 2) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209725) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 16386348587
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c4031f0c4cf1f030ccc0000c00f003ccc
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ff0cbc3330f7c3d30c8c3f
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 17666348587
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff0cccf2f3cbc3f30c803100f4ccc0000c00f333c32
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 22786348587
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13330fcc00c4c0c0000c003c00f0c
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffff300fff3330c8f32f0cfcf3
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 1029548747
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf1f3c4c31f3f0031f0c703cf0f0c000003000f000cfc
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccef0cfc0e30cbc3233383fd3ff4cfd30f7c3df3f7ffd
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 1032748747
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333bc330ff73fd30cb03100f4cfc0000c0000c703d
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 1035948747
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1c0c43f1cfc4cfcf3f00fc0000c00c3f0031
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33c038ccef33bffd00cb3fdc0f43fd3ff4c32
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 1061548747
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f403100f4c3df0f0cfc0000c00f003cfc
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc3e33fbcfefff4c32f3f43fd3ff7c32
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 1064748747
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3333fbcfe30c8ffdfff7c32f0f403100f4cfc0000c00f3f03fd
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 1067948747
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3333fbcfef0cbffd30cbc3e0ff403100f4cfc0000c00f3f0ffd
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 1032748767
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cef0ccc0e03f4c320f3b03100f4cfc0000c0000c703d
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 1045548767
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf30f38c323ccbc3300c4cfc3ff03000000c003c0003d
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 1061548767
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc320ff80310000c0033f003d
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 1064748767
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d00c7c3100f4cfc0000c00f003cfc
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330ff8ffefffbc3233f7cfd30cbc3e
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 1067948767
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333ffbffef3fbc3e33f83fe30c803100f4cfc0000c00f3f3c32
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 1080748767
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc03d30c83fe3ff00310000c0033f03f1
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 22786348787
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03d30cbc333ff00310000c0033f03f1
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 1109548767
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3cf003100f4f000000c000c00c3c
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f33bc33fccff0e30c8f32f0380ce
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 1141548527
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff403100f4cfd0c30ccc0000c003c00fcc
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3cfcfe3ccbc3efcfbffe
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 3707948407
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2cfc8ff230cbcfdcff43f2c3f403dc0f40310000c00c0c4cfd
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fffef0cfccfcffbcfe0ffb0fef0f80fe33f8ffe
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 16507948407
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbcfdfff4c3200f7c3d0000c0000c4cfd
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffffffbc3333fc3fef0f8cfef3f8ffe
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 1173548447
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccef0cf03d03c403d30cb30c00c4c0c0000c000c33031
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 1173548527
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0cccce3f3bf3330c803100f4f000000c000c30f32
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 1173548547
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0cccce3f3bf3330c803100f4f000000c000c30f32
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 1173548567
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3200c403d00c8f000000c000c0030c
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33ccff33f3ccc330338cce3f3bc33
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 1173548647
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313cf3f3c00c7c3c0000c00f00033c
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0c8ccef33bc3df3c403d30f4c32
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 1173548687
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3200c403d30c8f000000c000c0033c
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcff330f38fcef0cccf3
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 1173548747
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4f3c00c40f100f0c3c0000c003c0033c
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf33c38cce30c8f323038fce
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 2456748407
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7c3100f4c3df00003100030003000c31
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cccef33bc33f0c8cf23cf7f3d30cbcf2
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 3736748407
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf703d0cf70310000c0000c403d
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fccef0cfcf2fcf4c3233c8cce
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 15256748407
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d30f7c3d0cf40310000c00f00003d
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffccef0cfcf230cbc3233c8cce
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 16536748407
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d00f4c3df0f40310000c00f003c31
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f333bccef0cccf2fcf4c32f0cbcf2
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 2463148407
noncomputable def c259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3d3cc7f31f0c403130c433133000c0c300c000003000f003cc0
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0ff0ccccef33bc0f33c8c32f0c8f3df0f433dfcf7cf2
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c259t⟩
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 8863148407
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc30ffcccfcef0cfcf33cc803d30c8f000000c0000c4cce
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 15263148407
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d3cf403d30f7c3d3303cc00000c00f000031
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffc33f0fc33ff3c8cce30cbc3233cbcce
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 1205548427
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc03d30c8cfe03303cc0000c000030031
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 1205548447
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef0cc0fd30c8c3e0f300310000c00033003d
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 1205548527
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33ff8f3233fbc3300f43cc00c43000000c003c00c32
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 1205548627
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c0000c00f000cfc
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f8c3200f4c3df0f7c32
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 1205548647
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3ff3ffc00c7cfc0000c0033f03fc
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3fbc3233f7cfd30cbc3e
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 1205548667
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3233f80310000c000ff003d
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 1205548747
noncomputable def c268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffef0ccc3200f43fd33f8ffc00c4cfc0000c000ff03f1
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c268t⟩
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  decide +kernel
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 1208748407
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3233f803d0000c0000c43fd
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 3771948407
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2ffc83f2cff4c32cfc803dc0f40310000c00c0c70fd
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccffffbc33f33c3fecff8cfe03fb0fef3f8ffe
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 16571948407
noncomputable def c271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f3f7ffd30c803d0000c0000c7c3d
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffffffbc3333fc3fef0f8cfef3f8ffe
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c271t⟩
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tl.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 3775148407
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cc3e33fbc3300f40fd0000c0000c4c32
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 8895148407
noncomputable def c273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff3cfff3f0cccfe3ffbf3330c803100f43000000c003c00f32
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c273t⟩
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  decide +kernel
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 16575148407
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd30c803d0000c0000c7c3d
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff33fbcfef0cfcff
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 8898348447
noncomputable def c275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33333f03d03c403d30cb30c00c4c0c0000c000c33031
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c275t⟩
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  decide +kernel
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 8898348567
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3200c403d00c8f000000c000c0030c
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfffcc0cf333ff3330cfc333ccfcf3
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 8898348647
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313cf3f3c00c7c3c0000c00f00033c
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0cbc33333fc3df3c403d30f4c32
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 8898348767
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3200c403d30c803c0000c003c0033c
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333fff3f0cff33f3ccc0f
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 11477548407
noncomputable def c279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3cfc33fccfff33cc803d30c8f000000c0000c430e
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c279t⟩
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  decide +kernel
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 21698348767
noncomputable def c280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f2f0cccff00c403d0000c000ff0c32
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c280t⟩
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  decide +kernel
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 22984748407
noncomputable def c281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccffcff4c32333803dc0f40310000c00c0c43fd
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c281t⟩
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  decide +kernel
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 23000748407
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd3cf7f3d33f4c3df0f40310000c0000f433d
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff33bc33f0ffcf2f03bc32fff4c3233c8cce
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 23016748407
noncomputable def c283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccff33f8c32f0cbcfe3ff7c3d0ff40310000c0000f7ffd
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c283t⟩
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  decide +kernel
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 23019948407
noncomputable def c284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccff33fbc32f0fbcfefff43fd3ff40310000c0000f4c32
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c284t⟩
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  decide +kernel
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 23023148407
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7cfd0ff403d0000c0000c4cfd
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffcfe30cbc3e33fbc33
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 23032748407
noncomputable def c286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30c8cfef0cc03d0000c0000c43fd
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c286t⟩
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  decide +kernel
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 23035948407
noncomputable def c287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcffe33f83fef0cc3fd30c80310000c0000f43f2
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c287t⟩
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  decide +kernel
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 24264748407
noncomputable def c288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333fc3ce30c8c0ecf3803dc0f40310000c00c0c40fd
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c288t⟩
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  decide +kernel
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 24277548407
noncomputable def c289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfffffcccfffccc3cef0cfcf330c803100f43000000c003c00f32
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c289t⟩
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  decide +kernel
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 24296748407
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd00f4c3df0f40310000c00f003c31
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffffbc3333fc3fe30cbc32f0f8ffe
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 1119468467
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3d0cf403103303cc03c4fc03030f000000c003300f0c
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330ccc0ce003830e0f38cf2cfc8f3230cb332c3c8ff2
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 3845868487
noncomputable def c292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c00e003cc320cf403233c83310f30031330000030000c0033003d
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c292t⟩
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  decide +kernel
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 3849068487
noncomputable def c293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c00e003cc320cf403233c83310f30031330000030000c0033003d
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c293t⟩
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  decide +kernel
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 3877868487
noncomputable def c294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c03e003cc320cf403233c83310f30031330000030000c0033003d
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c294t⟩
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  decide +kernel
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 3881068487
noncomputable def c295tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330cc0f3000c00000c00f0030c0
noncomputable def c295tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc703130c4fcc33303cccf30031
noncomputable def c295tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c295tll c295tlr
noncomputable def c295trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcb33d3cf4c3d3cc403dc0f433d
noncomputable def c295trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f00f033c03ef0c8cf2f3c800f
noncomputable def c295tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c295trl c295trr
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c295t⟩
theorem c295tll_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tll.values = true := by
  decide +kernel
theorem c295tlr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tlr.values = true := by
  decide +kernel
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c295tll c295tlr (by decide +kernel) c295tll_closed c295tlr_closed
theorem c295trl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295trl.values = true := by
  decide +kernel
theorem c295trr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295trr.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c295trl c295trr (by decide +kernel) c295trl_closed c295trr_closed
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 5314668487
noncomputable def c296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c003003cc320cf403233c83310f30031330000030000c0033003d
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c296t⟩
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  decide +kernel
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 18114668487
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf703d00c4fccff330310f300ccc330cc00000c00f3033cc
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03f300fc0330fcc3233cbf3dccf4f3dc0cbcf2
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 21954668487
noncomputable def c298tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cc3330c0cf0300ccc300cc00000c000303cc0
noncomputable def c298tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc4331ccc4f31ff300310f333cc3f33031
noncomputable def c298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c298tll c298tlr
noncomputable def c298trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33dccf7ff100f703d0fc73f1c3c4cf1f3c4ff1
noncomputable def c298trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ff33cbcf2fcf403230cb003
noncomputable def c298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c298trl c298trr
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c298t⟩
theorem c298tll_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tll.values = true := by
  decide +kernel
theorem c298tlr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tlr.values = true := by
  decide +kernel
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c298tll c298tlr (by decide +kernel) c298tll_closed c298tlr_closed
theorem c298trl_closed : every (GhostNGram.checkLocal c298M c298S 1) c298trl.values = true := by
  decide +kernel
theorem c298trr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298trr.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c298trl c298trr (by decide +kernel) c298trl_closed c298trr_closed
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 22338668487
noncomputable def c299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fc03d30cb00303300310000c0030300f1
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c299t⟩
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  decide +kernel
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 5250668587
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303003c03d30c800303300310000c0030300f1
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 18050668587
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c40cc0000c0030330cc
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcf0300fc303c0f4c32300f303
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 24450668587
noncomputable def c302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fc03d30c830303300310000c0030300f1
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c302t⟩
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  decide +kernel
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 2818668587
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c8303030c0310000c00033003d
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 15618668587
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf100c4c31f0c40cc3333c000000c00f033ccc
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30ffc3f0cfc303030cc3230f7c3df0c803f
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 16898668587
noncomputable def c305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c8303030c0310000c00033003d
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c305t⟩
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  decide +kernel
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 5890668587
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f403dc0f4cf1c0c4c31f3c7cccc330cccf0300003003c000330031
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0ff03f0f3303c30ffccf3333ccf03330cbc320ccc0f3
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 18690668587
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3d00c7c3133c40cc3333c000000c00f033ccc
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f0ccccf330cbc32f0cfcf3
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 3458668587
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3ccf330ccf333fccf03dc0c403dc33000030000cc00c4c32
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 16258668587
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c7ccc00c7c31f0300cc0000c00f000ccc
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33ff0c833330f7c3d30c8cf3
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 16450668587
noncomputable def c310tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc33fc03033c0c3c03f000000c00f003cc0
noncomputable def c310tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7c313cc7f31ff300313333ccc3f30c31
noncomputable def c310tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c310tll c310tlr
noncomputable def c310trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8f3dfcf4c3200f4c3df3c4ff1ffc7c3d
noncomputable def c310trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f0ccc03ffccbcf2ffc8c3f
noncomputable def c310tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c310trl c310trr
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c310t⟩
theorem c310tll_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tll.values = true := by
  decide +kernel
theorem c310tlr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tlr.values = true := by
  decide +kernel
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c310tll c310tlr (by decide +kernel) c310tll_closed c310tlr_closed
theorem c310trl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310trl.values = true := by
  decide +kernel
theorem c310trr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310trr.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c310trl c310trr (by decide +kernel) c310trl_closed c310trr_closed
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 527468667
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc3230380310000c0003f003d
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 3845868687
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30310ff33fc00c40fc0000c0033030fc
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf33cb00e303f032c0f433dccf4c32
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 3849068687
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30310ff33fc00c40fc0000c0033030fc
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf33cb00e303f032c0f433dccf4c32
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 3877868687
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30310ff33fc00c40fc0000c0033030fc
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf33cb03e303f032c0f433dccf4c32
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 3881068687
noncomputable def c315tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f00fcc3f0cc00000c00f003cc0
noncomputable def c315tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf703130c7ffc0ff33fc3ff0031
noncomputable def c315tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c315tll c315tlr
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333f03e33cbcf2303cc32fcf7032ccf4c3df0f433d3cf7c32
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c315t⟩
theorem c315tll_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tll.values = true := by
  decide +kernel
theorem c315tlr_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tlr.values = true := by
  decide +kernel
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c315tll c315tlr (by decide +kernel) c315tll_closed c315tlr_closed
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 5314668687
noncomputable def c316tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f3cc003f30c00000c000300cc0
noncomputable def c316tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4331ccc4031cff0ffcfff3031
noncomputable def c316tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c316tll c316tlr
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc0f333f003f3c8003c03cc32fcf4032ccf403dc0f433d3cf4cf2
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c316t⟩
theorem c316tll_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tll.values = true := by
  decide +kernel
theorem c316tlr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tlr.values = true := by
  decide +kernel
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c316tll c316tlr (by decide +kernel) c316tll_closed c316tlr_closed
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 18114668687
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d0cf4ffcfff0031f3000fc0000c0033003fc
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff33cbcf2fcf703230cbc03
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 21823468687
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffd30c8cfd00f40fd0ff4ffc00c40fc0000c0033f03f1
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffffe30ffcfef0f8cfe3ffbc3f
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 23097068687
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc0fe0ff4c3233f80310fc40fc0000c0033f003d
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 25410668687
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3200c43f100f4cfc0000c0003f0ffc
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 1295468747
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc4031c0c43f1c3f0cfc0000c0003f3cfc
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc32333bccecff4ffd00f703d0ff7ffd
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 2575468747
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc4031c0c43f1c3f0cfc0000c0003f3cfc
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc32333bccecff4ffd00f703d0ff7ffd
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 7695468747
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccec03c03d0ff4c3233f00310000c0003f03f1
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 8975468747
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300ff0c8cce0ff403d30f4c3230c4cfc00c7c000000c0003f03f1
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 10255468747
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccec03c03d0ff4c3233f00310000c0003f03f1
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 14095468747
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc4031c0c43f1c3f0cfc0000c0003f3cfc
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcc32333bccecff4ffd00f703d0ff7ffd
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 15375468747
noncomputable def c327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f13fc4c3100c70310fc70fc33f3c000000c0003f3cfc
noncomputable def c327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccec0ffc32fff4c3233383fdcff4c3d00f703df0f4ffd
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c327t⟩
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tl.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tr.values = true := by
  decide +kernel
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 16655468747
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc4031c0c43f1c3f0cfc0000c0003f3cfc
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcc32333bccecff4ffd00f703d0ff7ffd
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 20495468747
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc43fc3ff00313f000fc0000c003300cfc
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcfcec0ff0ff33c8ff20cf43fd30c8cce
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 23055468747
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3ff00310fc4cfc0000c0003f03fc
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fccce30c8cf23fc8fce
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 1327468747
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c310fc7cfc00c4c31f0000fc00030003000cfc
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc3233fbcfe3ff7ffd30f7c3d0ff4c32
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 2607468747
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc4031c0c43f1c3f0cfc0000c0003f3cfc
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc3233fbcfecff4ffd00f703d0ff7ffd
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 9007468747
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef03cc3230f43fdf0c80310fc40fc0000c0033f003d
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 14127468747
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3df3f00310fc40fc0000c00f000cfc
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0c8cfef3fbffdf0f43fd3ff4c32
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 15407468747
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4031f0c43f103f0cfc0000c00f003cfc
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0c8cfef3fbffdf0f43fd3ff4c32
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 16687468747
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccfef3f8c323ff7ffdf0c803d00c43f133f000030000fcf3f03fd
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 20527468747
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef0fc03d0ff4c3233f00310000c0003f03f1
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 23087468747
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef0fc03d0ff4c3233f00310000c0003f03f1
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 137068787
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c330c80fdc3f4c0e00f4031c0c40fc0000c00c3f303d
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 143468787
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0cc0ec3f4c32c00f03dc0c403dc3f000030000fc00c40fd
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 175468787
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f703100f70fc0000c0003f0031
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0fc03c3f4c3230f83c3
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 201068787
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3203380310000c0003f003d
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 2818668787
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc320f0c0310000c0003f003d
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 777068787
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfc0ef3f4c320fcf03dc0c403dc3f000030000fc00c4cfd
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 796268787
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33d33f43310ff003100f4cc03f00f000000c0003000fc
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0fcff0ef038f0ef338ff20038f3200c8c3233c8c0e
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 825068787
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333f4c32f0f80310000c0003f003d
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 828268787
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf4cfd00c433100f4fc003f0cc00000c000f003fc
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0fcfcfe0ff8ffe3fcbc3e30c8cf20fc8cfe
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 841068787
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f338c3233383f300f4031c0c40fc0000c00c3f303d
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 3458668787
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfffccccfcfccc320fccff300f4031c0c40fc0000c00c3f303d
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 1036428487
noncomputable def c350tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c7c0c00c7cc00000c003300c0c
noncomputable def c350tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf433dccf403dc3c4cf1f3c703d
noncomputable def c350tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c350tll c350tlr
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccccef33b00e33cbcf2303b032fff4032cff40fdc3f43fd3ff4c32
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c350t⟩
theorem c350tll_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tll.values = true := by
  decide +kernel
theorem c350tlr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tlr.values = true := by
  decide +kernel
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c350tll c350tlr (by decide +kernel) c350tll_closed c350tlr_closed
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 1164428487
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd00f4cf1f3c703d03c4031c0c4c0c0000c00f0330f1
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccec0ccc0ef3cb00e333b03230cbffdcff4ffd00c8cf2
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 527628407
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc32303803d0000c0000c40fd
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 8271628407
noncomputable def c353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0ec00cc0300f40fd0000c0000c4c32
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c353t⟩
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  decide +kernel
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 21071628407
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0cc403d0cf4cc00000c000300031
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0300fccce30c8cf2303b003
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 2319628407
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333d00f703d0cf40310000c003303031
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3038ccec0ccc32c3f43fdcff4cf2
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 3599628407
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333d00f703d0cf40310000c003303031
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3038ccec0ccc32c3f43fdcff4cf2
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 11279628407
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cf00f3038c3233c8cce03f403d0cf4cc00000c0000c43fd
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 15119628407
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333d00f703d0cf40310000c003303031
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3038ccec0ccc32c3f43fdcff4cf2
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 16399628407
noncomputable def c359tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4031c0c4cc00000c00f003cc0
noncomputable def c359tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4f3dfcf433dc0f4c3df0f733d
noncomputable def c359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c359tll c359tlr
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffccec0cfc0ef3c8c0e333bc32fff4c32cff4cfdf3f43fd3ff4cf2
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c359t⟩
theorem c359tll_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tll.values = true := by
  decide +kernel
theorem c359tlr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tlr.values = true := by
  decide +kernel
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c359tll c359tlr (by decide +kernel) c359tll_closed c359tlr_closed
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 24079628407
noncomputable def c360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cf03f3038c3233c8cce03f403d0cf4cc00000c0000c43fd
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c360t⟩
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  decide +kernel
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 2447628407
noncomputable def c361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cccec0cccf2cff4c32303b0fdc0f40fdc0c4000300003100f43fd
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c361t⟩
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  decide +kernel
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 3727628407
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cccec0cccf2cff4c32303b0fdc0f40fdc0c4000300003100f43fd
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 8847628407
noncomputable def c363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf00f33c8c0e33380fd0ff40310000c0000f4c32
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c363t⟩
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  decide +kernel
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 10127628407
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd30f7c3d03f4c31f0c7c000000c0000c403d
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf00ff038ccef338cf2f3c8c323ff7ffdf0c8c0e
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 11407628407
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf00f33c8c0e33380fd0ff40310000c0000f4c32
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 15247628407
noncomputable def c366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcccec0cccf2cff4c32303b0fdc0f40fdc0c4000300003100f43fd
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c366t⟩
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  decide +kernel
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 16527628407
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd03f4c3df0f70fd00f703130c7c000000c0000c703d
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c0fccce303bc0ef33bc3233cbffdcff4ffd30cbcf2
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 17807628407
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcccec0cccf2cff4c32303b0fdc0f40fdc0c4000300003100f43fd
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 19087628407
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff40fdc3f43fdc0c403d0000c0000c703d
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc0ccc3300ff0ce33c8c0e0338cce
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 21647628407
noncomputable def c370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cf03f3038c3233c8cce03f403d0cf4cc00000c0000c43fd
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c370t⟩
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  decide +kernel
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 24207628407
noncomputable def c371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf03f33c8c0e33380fd0ff40310000c0000f4c32
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c371t⟩
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  decide +kernel
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 3791628407
noncomputable def c372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0ec0cccf300f40fd0000c0000c4c32
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c372t⟩
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  decide +kernel
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 8911628407
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3200f40fd30c8f000000c000c00031
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3f33fcf0f33c3b033cccccf3
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 16591628407
noncomputable def c374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccf3f03b033f3ccc3233f7cfd00f4000300003103f4c0e
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c374t⟩
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  decide +kernel
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 21711628407
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd0ff433100f433d0f00fc00000c003300031
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffccf3c0ff0ff3338fce33c8ff2303b033
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 1052428487
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff40320cf40f100f40fd3c30fc03030f000000c003300031
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f3cfcf0333338fceccccc0e0c38ff23cc8cf20038f0e
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 1180428487
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc8c3200f40fd0ff4f0c00c4f000000c0030300f1
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf3f33f3b033cccc30e3c3800e33c8ff23038cce
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 1180428687
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3230c80f100f40fd30f0f3c0000c003c00031
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf33c38cce0038c0e0c38fce
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 10271628447
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03d300c400f1000f4300c000003000cc0000031
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003f300e0003f3032303f400320c0c8300e
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 2) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 10271628647
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03d3c0c400f1000f4303c000003000fc0000031
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c03ff00e0003ff0323c3f400320c0c8300e
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 2) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 23071628427
noncomputable def c381tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c330cc0cf300c00ccc00300c00000300000c00330c0
noncomputable def c381tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfd000f4c03d30cf4c3310f3300031300c403f1
noncomputable def c381tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c381tll c381tlr
noncomputable def c381trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3cb30f2033c83cf2cc0c800f200ff4c3fd0c0c830f2
noncomputable def c381trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f000fcc03f00cfc3ccecc03830cecc33b3cce
noncomputable def c381tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c381trl c381trr
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c381t⟩
theorem c381tll_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tll.values = true := by
  decide +kernel
theorem c381tlr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tlr.values = true := by
  decide +kernel
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c381tll c381tlr (by decide +kernel) c381tll_closed c381tlr_closed
theorem c381trl_closed : every (GhostNGram.checkLocal c381M c381S 2) c381trl.values = true := by
  decide +kernel
theorem c381trr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381trr.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c381trl c381trr (by decide +kernel) c381trl_closed c381trr_closed
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 2) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 23071628447
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3303230ff43032303f4c33d003f403fd000f4003100fc430cc0000030000f330c03d
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33f300fc033fcf33b30ce0f338003fcc03b3cf20c0380cf20c3cb30f20f3c830ce
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 2) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 23071628487
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c803d03f43fd33300310000c003c003f1
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cfcf0e03c8cf23038cce
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 23071628627
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3f4f33d003f4003d000c403f13c0f430fc3c0f0f33cfc30000000c003f000ff3003cfc
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccfcf03f00cfffccefc3383cce000fff00eff3c8300efc3c83032fc0c800f2033c830ce
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 2) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 23071628647
noncomputable def c385tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cbf0323c3f4f33d003f4f3fd000f4003100fc430fc0000030000f3f0f03d
noncomputable def c385tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f3ccfc003f0f33bfcce3c0fff00e0c33bfcf2fc3c80cf20c03bf0ce
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c385t⟩
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tl.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tr.values = true := by
  decide +kernel
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 2) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 23071628687
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320fc403d03f4cfc0000c003c00031
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f0cfccce03c8c0e3c3803f
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 22383628407
noncomputable def c387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30c8c3ef00c03d0000c0000c40fd
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c387t⟩
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  decide +kernel
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 23663628407
noncomputable def c388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc3e03fbc0300f40fd0000c0000c4c32
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c388t⟩
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  decide +kernel
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 1071628527
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4fcc00c430c0000c003c00ccc
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3ccf3e30c8f3230fbc33
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 1071628567
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f4c3203c4fcc00c403d3330f0c0330f000000c0030303cc
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcccf33ccff33f3ccf3e30ccc3e3cc803e0cfbc33
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 6319628407
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff403d0000c0000c40fd
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f033f0cccfe33cbcf230fbcfe
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 23023628407
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33f7cfd0ff403d0000c0000c40fd
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33fccfe30c8c3ef0fbcfe
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 24303628407
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc3e0ffbc3300f40fd0000c0000c4c32
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 23094028487
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4c320fc403d03f43cc3f300cc0000c003330031
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3fccfe3ff8ff233c83f230f803f
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 2620428487
noncomputable def c395tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1ff30031c0c7ccc0000c003330fcc
noncomputable def c395tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff703d3fc7ff100f40fd
noncomputable def c395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c395tll c395tlr
noncomputable def c395trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30feffc8c3e03fb3f2fff4c320fc8ff2
noncomputable def c395trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33cffef3f83fecffbffe
noncomputable def c395tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c395trl c395trr
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c395t⟩
theorem c395tll_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tll.values = true := by
  decide +kernel
theorem c395tlr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tlr.values = true := by
  decide +kernel
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c395tll c395tlr (by decide +kernel) c395tll_closed c395tlr_closed
theorem c395trl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395trl.values = true := by
  decide +kernel
theorem c395trr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395trr.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c395trl c395trr (by decide +kernel) c395trl_closed c395trr_closed
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 7740428487
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00c43f100f4ccc0000c003c00fcc
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33cf3e3cc83f230f80fe
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 9020428487
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f4f3d03f403d3cc43f130f40313330fccf3000003003c00ff00c31
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f00fc33cffef3f83fefff80fe30fbc3e0fc8c32f0cbcf2ffc8cfe
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 10300428487
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00c43f100f4ccc0000c003c00fcc
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33cf3e3cc83f230f80fe
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 15420428487
noncomputable def c399tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc310fc7fcc00c70313333ccc0000c00f000fcc
noncomputable def c399tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdc0f4c3d3fc7ff100f7c3d
noncomputable def c399tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c399tll c399tlr
noncomputable def c399trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fb3f23fcbff230cbc32cff4ffdfff43f2
noncomputable def c399trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfffffec0ff0ff0ffb3fec3f8cfef3f8ffe
noncomputable def c399tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c399trl c399trr
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c399t⟩
theorem c399tll_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tll.values = true := by
  decide +kernel
theorem c399tlr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tlr.values = true := by
  decide +kernel
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c399tll c399tlr (by decide +kernel) c399tll_closed c399tlr_closed
theorem c399trl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399trl.values = true := by
  decide +kernel
theorem c399trr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399trr.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c399trl c399trr (by decide +kernel) c399trl_closed c399trr_closed
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 16700428487
noncomputable def c400tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1ff30031c0c7ccc0000c003330fcc
noncomputable def c400tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff703d3fc7ff100f40fd
noncomputable def c400tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c400tll c400tlr
noncomputable def c400trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30feffc8c3e03fb3f2fff4c320fc8ff2
noncomputable def c400trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcffef3f83fecffbffe
noncomputable def c400tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c400trl c400trr
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c400t⟩
theorem c400tll_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tll.values = true := by
  decide +kernel
theorem c400tlr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tlr.values = true := by
  decide +kernel
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c400tll c400tlr (by decide +kernel) c400tll_closed c400tlr_closed
theorem c400trl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400trl.values = true := by
  decide +kernel
theorem c400trr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400trr.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c400trl c400trr (by decide +kernel) c400trl_closed c400trr_closed
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 20540428487
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f43fd0fc403d0cf4ccc3f30cc00000c003f00031
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffc3fe3ffb03f30f80fe33c83f23fc8cfe
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 23100428487
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c803d03f43fd3f300310000c0033303f1
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcffec0ff0ff03f8cfe0fc8ff230f83fe
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 2620428687
noncomputable def c403tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1fff0031c0c7cfc0000c0033f0ffc
noncomputable def c403tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff703d3fc7ff100f40fd
noncomputable def c403tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c403tll c403tlr
noncomputable def c403trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30feffc8c3e03fb3f2fff4c320fc8ff2
noncomputable def c403trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33cffef3f83fecffbffe
noncomputable def c403tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c403trl c403trr
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c403t⟩
theorem c403tll_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tll.values = true := by
  decide +kernel
theorem c403tlr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tlr.values = true := by
  decide +kernel
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c403tll c403tlr (by decide +kernel) c403tll_closed c403tlr_closed
theorem c403trl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403trl.values = true := by
  decide +kernel
theorem c403trr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403trr.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c403trl c403trr (by decide +kernel) c403trl_closed c403trr_closed
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 3900428687
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff200fc8f3f20c0c833fd0fff4f0f2000f4003103fc433fc0000030000fff000fd
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcf3c33cf3cf0fff80ffef3ff8fffe0cff8f0fef0ff800fef00f8303ef03f8f3fe
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 2) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 9020428687
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc3233f4f3d03f4ffd00f40310fc4cfc0000c003ff0c3d
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fffe0ff8ffef03c0fe33f8c3e0fcbff2f0fbcfe
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 10300428687
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00c43f100f4cfc0000c003c00ffc
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33cf3e3cc83f230f80fe
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 15420428687
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfdf0f403d30f40fdf0c4ffc00c7c000000c0033f03f1
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffffff83fe3ffbc3f33fbc3e03f83f230cbc3230fbcfe
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 16700428687
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc3203f4cfdf3f40310fc4cfc0000c003ff003d
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcffefffbc3f33fbcfe30fbc3e03f83fe
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 20540428687
noncomputable def c409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff30f8c320fc80fe00f40310fc4cfc0000c003ff00fd
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c409t⟩
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  decide +kernel
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 21820428687
noncomputable def c410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffd30c803d03f4cfd3ff00310000c0033f03f1
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcffefffbc3f33fbcfe30fbc3e03f83fe
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c410t⟩
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 23100428687
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320fc403d03f4ffc0000c0033f0031
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fc3fe30f80fe33f8ffe
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 10303628447
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0fd300f400fd333c4c0f1033c4003d000c4330cccc333000000003000cc030c031
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333ccccf0033c333ecccf8c0cf0c0f83332ccccb3032333f4303200ccb303e
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 2) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part045
