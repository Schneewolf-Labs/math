import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c4226M : Machine 4 := unpackMachine4 16579076677
noncomputable def c4226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc0d3337ccd30c40f100c3c3030f30f1
noncomputable def c4226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff33cfcf3c0ffcff
noncomputable def c4226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c4226tl c4226tr
noncomputable def c4226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4226t⟩
theorem c4226tl_closed : every (GhostNGram.checkLocal c4226M c4226S 1) c4226tl.values = true := by
  decide +kernel
theorem c4226tr_closed : every (GhostNGram.checkLocal c4226M c4226S 1) c4226tr.values = true := by
  decide +kernel
theorem c4226t_closed : every (GhostNGram.checkLocal c4226M c4226S 1) c4226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c4226tl c4226tr (by decide +kernel) c4226tl_closed c4226tr_closed
noncomputable def c4226 : VerifiedNonhalting4 := ⟨c4226M,
  GhostNGram.check_neverHalts c4226M c4226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4226t_closed)⟩
noncomputable def c4227M : Machine 4 := unpackMachine4 15382308677
noncomputable def c4227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fccfff0c800e3038c0df034c3c00c003c03c4c32
noncomputable def c4227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4227t⟩
theorem c4227t_closed : every (GhostNGram.checkLocal c4227M c4227S 1) c4227t.values = true := by
  decide +kernel
noncomputable def c4227 : VerifiedNonhalting4 := ⟨c4227M,
  GhostNGram.check_neverHalts c4227M c4227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4227t_closed)⟩
noncomputable def c4228M : Machine 4 := unpackMachine4 15401508677
noncomputable def c4228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c4cf1f3c7c3c00c3c3030f3c31
noncomputable def c4228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3cfbf3e33ffc3ef337c3230f833e
noncomputable def c4228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4228tl c4228tr
noncomputable def c4228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4228t⟩
theorem c4228tl_closed : every (GhostNGram.checkLocal c4228M c4228S 1) c4228tl.values = true := by
  decide +kernel
theorem c4228tr_closed : every (GhostNGram.checkLocal c4228M c4228S 1) c4228tr.values = true := by
  decide +kernel
theorem c4228t_closed : every (GhostNGram.checkLocal c4228M c4228S 1) c4228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4228tl c4228tr (by decide +kernel) c4228tl_closed c4228tr_closed
noncomputable def c4228 : VerifiedNonhalting4 := ⟨c4228M,
  GhostNGram.check_neverHalts c4228M c4228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4228t_closed)⟩
noncomputable def c4229M : Machine 4 := unpackMachine4 15414308677
noncomputable def c4229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc3230f80f100c0c3c03f3c0d
noncomputable def c4229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4229t⟩
theorem c4229t_closed : every (GhostNGram.checkLocal c4229M c4229S 1) c4229t.values = true := by
  decide +kernel
noncomputable def c4229 : VerifiedNonhalting4 := ⟨c4229M,
  GhostNGram.check_neverHalts c4229M c4229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4229t_closed)⟩
noncomputable def c4230M : Machine 4 := unpackMachine4 15363116677
noncomputable def c4230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c4cf1f3c7c3c00c3c3030f3c31
noncomputable def c4230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3cfff3f33ffc3ff337c3230fc33f
noncomputable def c4230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4230tl c4230tr
noncomputable def c4230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4230t⟩
theorem c4230tl_closed : every (GhostNGram.checkLocal c4230M c4230S 1) c4230tl.values = true := by
  decide +kernel
theorem c4230tr_closed : every (GhostNGram.checkLocal c4230M c4230S 1) c4230tr.values = true := by
  decide +kernel
theorem c4230t_closed : every (GhostNGram.checkLocal c4230M c4230S 1) c4230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4230tl c4230tr (by decide +kernel) c4230tl_closed c4230tr_closed
noncomputable def c4230 : VerifiedNonhalting4 := ⟨c4230M,
  GhostNGram.check_neverHalts c4230M c4230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4230t_closed)⟩
noncomputable def c4231M : Machine 4 := unpackMachine4 15375980677
noncomputable def c4231tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc400f103fc4fff10cff3f3fc000c0f0300c0f33031
noncomputable def c4231tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3fff0cef00fc30fff0ff4f0320c3f730fd00ff4f0ce
noncomputable def c4231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c4231tl c4231tr
noncomputable def c4231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c4231t⟩
theorem c4231tl_closed : every (GhostNGram.checkLocal c4231M c4231S 2) c4231tl.values = true := by
  decide +kernel
theorem c4231tr_closed : every (GhostNGram.checkLocal c4231M c4231S 2) c4231tr.values = true := by
  decide +kernel
theorem c4231t_closed : every (GhostNGram.checkLocal c4231M c4231S 2) c4231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c4231tl c4231tr (by decide +kernel) c4231tl_closed c4231tr_closed
noncomputable def c4231 : VerifiedNonhalting4 := ⟨c4231M,
  GhostNGram.check_neverHalts c4231M c4231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4231t_closed)⟩
noncomputable def c4232M : Machine 4 := unpackMachine4 15407980677
noncomputable def c4232tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fdfc3f403fd0c3f4f03dfc0f4f0fd003c43ffcfc0c4303c000c3f0300cff00ff1
noncomputable def c4232tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfffffff0c3fcfffefc0fff0ff3c3fbfffd3c0c83ffdfcff40ffd3fff4f3fe
noncomputable def c4232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c4232tl c4232tr
noncomputable def c4232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4232t⟩
theorem c4232tl_closed : every (GhostNGram.checkLocal c4232M c4232S 2) c4232tl.values = true := by
  decide +kernel
theorem c4232tr_closed : every (GhostNGram.checkLocal c4232M c4232S 2) c4232tr.values = true := by
  decide +kernel
theorem c4232t_closed : every (GhostNGram.checkLocal c4232M c4232S 2) c4232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c4232tl c4232tr (by decide +kernel) c4232tl_closed c4232tr_closed
noncomputable def c4232 : VerifiedNonhalting4 := ⟨c4232M,
  GhostNGram.check_neverHalts c4232M c4232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4232t_closed)⟩
noncomputable def c4233M : Machine 4 := unpackMachine4 15375988677
noncomputable def c4233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c4c3df0f4c3100c3c3030f00f1
noncomputable def c4233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff00ff03f03fc3ce033b0ce333b3ce
noncomputable def c4233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4233tl c4233tr
noncomputable def c4233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4233t⟩
theorem c4233tl_closed : every (GhostNGram.checkLocal c4233M c4233S 1) c4233tl.values = true := by
  decide +kernel
theorem c4233tr_closed : every (GhostNGram.checkLocal c4233M c4233S 1) c4233tr.values = true := by
  decide +kernel
theorem c4233t_closed : every (GhostNGram.checkLocal c4233M c4233S 1) c4233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4233tl c4233tr (by decide +kernel) c4233tl_closed c4233tr_closed
noncomputable def c4233 : VerifiedNonhalting4 := ⟨c4233M,
  GhostNGram.check_neverHalts c4233M c4233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4233t_closed)⟩
noncomputable def c4234M : Machine 4 := unpackMachine4 15382388677
noncomputable def c4234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdfcf4cfdf3f4f3c03c4c3c00c03300cf3c3d
noncomputable def c4234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc3ce3f38cff3fcbff2fcc8cf2f3c8cce
noncomputable def c4234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4234tl c4234tr
noncomputable def c4234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4234t⟩
theorem c4234tl_closed : every (GhostNGram.checkLocal c4234M c4234S 1) c4234tl.values = true := by
  decide +kernel
theorem c4234tr_closed : every (GhostNGram.checkLocal c4234M c4234S 1) c4234tr.values = true := by
  decide +kernel
theorem c4234t_closed : every (GhostNGram.checkLocal c4234M c4234S 1) c4234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4234tl c4234tr (by decide +kernel) c4234tl_closed c4234tr_closed
noncomputable def c4234 : VerifiedNonhalting4 := ⟨c4234M,
  GhostNGram.check_neverHalts c4234M c4234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4234t_closed)⟩
noncomputable def c4235M : Machine 4 := unpackMachine4 15391988677
noncomputable def c4235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffcfccff0cfcccef338f3ff0f4cf1f3c7c3c00c0c3c03c7c32
noncomputable def c4235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4235t⟩
theorem c4235t_closed : every (GhostNGram.checkLocal c4235M c4235S 1) c4235t.values = true := by
  decide +kernel
noncomputable def c4235 : VerifiedNonhalting4 := ⟨c4235M,
  GhostNGram.check_neverHalts c4235M c4235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4235t_closed)⟩
noncomputable def c4236M : Machine 4 := unpackMachine4 15407988677
noncomputable def c4236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c3100c3c3030f00f1
noncomputable def c4236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcffe33fbcfe0ffbffe
noncomputable def c4236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4236tl c4236tr
noncomputable def c4236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4236t⟩
theorem c4236tl_closed : every (GhostNGram.checkLocal c4236M c4236S 1) c4236tl.values = true := by
  decide +kernel
theorem c4236tr_closed : every (GhostNGram.checkLocal c4236M c4236S 1) c4236tr.values = true := by
  decide +kernel
theorem c4236t_closed : every (GhostNGram.checkLocal c4236M c4236S 1) c4236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4236tl c4236tr (by decide +kernel) c4236tl_closed c4236tr_closed
noncomputable def c4236 : VerifiedNonhalting4 := ⟨c4236M,
  GhostNGram.check_neverHalts c4236M c4236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4236t_closed)⟩
noncomputable def c4237M : Machine 4 := unpackMachine4 15414388677
noncomputable def c4237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc3233f80f100c0c3c0ff3c3d
noncomputable def c4237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4237t⟩
theorem c4237t_closed : every (GhostNGram.checkLocal c4237M c4237S 1) c4237t.values = true := by
  decide +kernel
noncomputable def c4237 : VerifiedNonhalting4 := ⟨c4237M,
  GhostNGram.check_neverHalts c4237M c4237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4237t_closed)⟩
noncomputable def c4238M : Machine 4 := unpackMachine4 16649508677
noncomputable def c4238t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf3ff30ff0f3fcf30e3ccc8f00e0c3ffc0cd003c7c0f1cc0f00030cc0c0303cf00c4f032
noncomputable def c4238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c4238t⟩
theorem c4238t_closed : every (GhostNGram.checkLocal c4238M c4238S 2) c4238t.values = true := by
  decide +kernel
noncomputable def c4238 : VerifiedNonhalting4 := ⟨c4238M,
  GhostNGram.check_neverHalts c4238M c4238S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4238t_closed)⟩
noncomputable def c4239M : Machine 4 := unpackMachine4 16649588677
noncomputable def c4239t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3fc3fff3cfc8f00e3cf3800f1f03f4303c000c33030f00c4f032
noncomputable def c4239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c4239t⟩
theorem c4239t_closed : every (GhostNGram.checkLocal c4239M c4239S 2) c4239t.values = true := by
  decide +kernel
noncomputable def c4239 : VerifiedNonhalting4 := ⟨c4239M,
  GhostNGram.check_neverHalts c4239M c4239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4239t_closed)⟩
noncomputable def c4240M : Machine 4 := unpackMachine4 17052644677
noncomputable def c4240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf200cbc32fcc8f3c00c033030f00f1
noncomputable def c4240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0c333fff0e303bc0e3c3bcce
noncomputable def c4240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c4240tl c4240tr
noncomputable def c4240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4240t⟩
theorem c4240tl_closed : every (GhostNGram.checkLocal c4240M c4240S 1) c4240tl.values = true := by
  decide +kernel
theorem c4240tr_closed : every (GhostNGram.checkLocal c4240M c4240S 1) c4240tr.values = true := by
  decide +kernel
theorem c4240t_closed : every (GhostNGram.checkLocal c4240M c4240S 1) c4240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c4240tl c4240tr (by decide +kernel) c4240tl_closed c4240tr_closed
noncomputable def c4240 : VerifiedNonhalting4 := ⟨c4240M,
  GhostNGram.check_neverHalts c4240M c4240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4240t_closed)⟩
noncomputable def c4241M : Machine 4 := unpackMachine4 17692644677
noncomputable def c4241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fcc80f10fc40323cf0cfc00c03f030f0ffc
noncomputable def c4241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffcceff380f3f038f0effc800e303bf0e
noncomputable def c4241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4241tl c4241tr
noncomputable def c4241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4241t⟩
theorem c4241tl_closed : every (GhostNGram.checkLocal c4241M c4241S 1) c4241tl.values = true := by
  decide +kernel
theorem c4241tr_closed : every (GhostNGram.checkLocal c4241M c4241S 1) c4241tr.values = true := by
  decide +kernel
theorem c4241t_closed : every (GhostNGram.checkLocal c4241M c4241S 1) c4241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4241tl c4241tr (by decide +kernel) c4241tl_closed c4241tr_closed
noncomputable def c4241 : VerifiedNonhalting4 := ⟨c4241M,
  GhostNGram.check_neverHalts c4241M c4241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4241t_closed)⟩
noncomputable def c4242M : Machine 4 := unpackMachine4 17756644677
noncomputable def c4242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cccff0038c0ef0383f100c8cfc00c0c3c03c7c32
noncomputable def c4242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4242t⟩
theorem c4242t_closed : every (GhostNGram.checkLocal c4242M c4242S 1) c4242t.values = true := by
  decide +kernel
noncomputable def c4242 : VerifiedNonhalting4 := ⟨c4242M,
  GhostNGram.check_neverHalts c4242M c4242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4242t_closed)⟩
noncomputable def c4243M : Machine 4 := unpackMachine4 16678316677
noncomputable def c4243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbccdf0c8cf2f0f00f100c3c3030f0ccd
noncomputable def c4243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3cfff3f33fbcfe0cfccff
noncomputable def c4243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4243tl c4243tr
noncomputable def c4243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4243t⟩
theorem c4243tl_closed : every (GhostNGram.checkLocal c4243M c4243S 1) c4243tl.values = true := by
  decide +kernel
theorem c4243tr_closed : every (GhostNGram.checkLocal c4243M c4243S 1) c4243tr.values = true := by
  decide +kernel
theorem c4243t_closed : every (GhostNGram.checkLocal c4243M c4243S 1) c4243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4243tl c4243tr (by decide +kernel) c4243tl_closed c4243tr_closed
noncomputable def c4243 : VerifiedNonhalting4 := ⟨c4243M,
  GhostNGram.check_neverHalts c4243M c4243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4243t_closed)⟩
noncomputable def c4244M : Machine 4 := unpackMachine4 16678388677
noncomputable def c4244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ffbc32f0f8ffe33f7cfc03c4c3c00c3c3033f3cfd
noncomputable def c4244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4244t⟩
theorem c4244t_closed : every (GhostNGram.checkLocal c4244M c4244S 1) c4244t.values = true := by
  decide +kernel
noncomputable def c4244 : VerifiedNonhalting4 := ⟨c4244M,
  GhostNGram.check_neverHalts c4244M c4244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4244t_closed)⟩
noncomputable def c4245M : Machine 4 := unpackMachine4 16678396677
noncomputable def c4245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff33fbcfef3ffc3233f7cfdf0f0030f0c0c3c03c7c3e
noncomputable def c4245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4245t⟩
theorem c4245t_closed : every (GhostNGram.checkLocal c4245M c4245S 1) c4245t.values = true := by
  decide +kernel
noncomputable def c4245 : VerifiedNonhalting4 := ⟨c4245M,
  GhostNGram.check_neverHalts c4245M c4245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4245t_closed)⟩
noncomputable def c4246M : Machine 4 := unpackMachine4 16681508677
noncomputable def c4246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c7c3c00c3c3030f3c31
noncomputable def c4246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fff3e33fc33ef337c32f0f8f3e
noncomputable def c4246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4246tl c4246tr
noncomputable def c4246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4246t⟩
theorem c4246tl_closed : every (GhostNGram.checkLocal c4246M c4246S 1) c4246tl.values = true := by
  decide +kernel
theorem c4246tr_closed : every (GhostNGram.checkLocal c4246M c4246S 1) c4246tr.values = true := by
  decide +kernel
theorem c4246t_closed : every (GhostNGram.checkLocal c4246M c4246S 1) c4246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4246tl c4246tr (by decide +kernel) c4246tl_closed c4246tr_closed
noncomputable def c4246 : VerifiedNonhalting4 := ⟨c4246M,
  GhostNGram.check_neverHalts c4246M c4246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4246t_closed)⟩
noncomputable def c4247M : Machine 4 := unpackMachine4 16681516677
noncomputable def c4247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cbc3ef337c3233c80f1f034c3c00c3c30f0c4ccd
noncomputable def c4247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0cfcf3ff3f8c3ff0fff3f
noncomputable def c4247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4247tl c4247tr
noncomputable def c4247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4247t⟩
theorem c4247tl_closed : every (GhostNGram.checkLocal c4247M c4247S 1) c4247tl.values = true := by
  decide +kernel
theorem c4247tr_closed : every (GhostNGram.checkLocal c4247M c4247S 1) c4247tr.values = true := by
  decide +kernel
theorem c4247t_closed : every (GhostNGram.checkLocal c4247M c4247S 1) c4247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4247tl c4247tr (by decide +kernel) c4247tl_closed c4247tr_closed
noncomputable def c4247 : VerifiedNonhalting4 := ⟨c4247M,
  GhostNGram.check_neverHalts c4247M c4247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4247t_closed)⟩
noncomputable def c4248M : Machine 4 := unpackMachine4 16681588677
noncomputable def c4248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff3ffbc3e0ffbffef3f40f133f4c3c00c3c30f0c7c32
noncomputable def c4248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4248t⟩
theorem c4248t_closed : every (GhostNGram.checkLocal c4248M c4248S 1) c4248t.values = true := by
  decide +kernel
noncomputable def c4248 : VerifiedNonhalting4 := ⟨c4248M,
  GhostNGram.check_neverHalts c4248M c4248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4248t_closed)⟩
noncomputable def c4249M : Machine 4 := unpackMachine4 16681596677
noncomputable def c4249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c3100c3c3030f00f1
noncomputable def c4249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0f8cfef3fbcff
noncomputable def c4249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4249tl c4249tr
noncomputable def c4249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4249t⟩
theorem c4249tl_closed : every (GhostNGram.checkLocal c4249M c4249S 1) c4249tl.values = true := by
  decide +kernel
theorem c4249tr_closed : every (GhostNGram.checkLocal c4249M c4249S 1) c4249tr.values = true := by
  decide +kernel
theorem c4249t_closed : every (GhostNGram.checkLocal c4249M c4249S 1) c4249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4249tl c4249tr (by decide +kernel) c4249tl_closed c4249tr_closed
noncomputable def c4249 : VerifiedNonhalting4 := ⟨c4249M,
  GhostNGram.check_neverHalts c4249M c4249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4249t_closed)⟩
noncomputable def c4250M : Machine 4 := unpackMachine4 16697508677
noncomputable def c4250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc8fcdf0c80f100c0c3c3cf0ccd
noncomputable def c4250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33fff3effcbc3e0cfbcfe
noncomputable def c4250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4250tl c4250tr
noncomputable def c4250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4250t⟩
theorem c4250tl_closed : every (GhostNGram.checkLocal c4250M c4250S 1) c4250tl.values = true := by
  decide +kernel
theorem c4250tr_closed : every (GhostNGram.checkLocal c4250M c4250S 1) c4250tr.values = true := by
  decide +kernel
theorem c4250t_closed : every (GhostNGram.checkLocal c4250M c4250S 1) c4250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4250tl c4250tr (by decide +kernel) c4250tl_closed c4250tr_closed
noncomputable def c4250 : VerifiedNonhalting4 := ⟨c4250M,
  GhostNGram.check_neverHalts c4250M c4250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4250t_closed)⟩
noncomputable def c4251M : Machine 4 := unpackMachine4 16697588677
noncomputable def c4251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff8cfff3fbc32f0f83fe33f40f10fc4cfc00c0c3c3ff0ffd
noncomputable def c4251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4251t⟩
theorem c4251t_closed : every (GhostNGram.checkLocal c4251M c4251S 1) c4251t.values = true := by
  decide +kernel
noncomputable def c4251 : VerifiedNonhalting4 := ⟨c4251M,
  GhostNGram.check_neverHalts c4251M c4251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4251t_closed)⟩
noncomputable def c4252M : Machine 4 := unpackMachine4 17084644677
noncomputable def c4252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcbf32f3c83f23cf00f100c033030f3c32
noncomputable def c4252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffffff83c333fc3fefcf8cfef3f8ffe
noncomputable def c4252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4252tl c4252tr
noncomputable def c4252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4252t⟩
theorem c4252tl_closed : every (GhostNGram.checkLocal c4252M c4252S 1) c4252tl.values = true := by
  decide +kernel
theorem c4252tr_closed : every (GhostNGram.checkLocal c4252M c4252S 1) c4252tr.values = true := by
  decide +kernel
theorem c4252t_closed : every (GhostNGram.checkLocal c4252M c4252S 1) c4252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4252tl c4252tr (by decide +kernel) c4252tl_closed c4252tr_closed
noncomputable def c4252 : VerifiedNonhalting4 := ⟨c4252M,
  GhostNGram.check_neverHalts c4252M c4252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4252t_closed)⟩
noncomputable def c4253M : Machine 4 := unpackMachine4 17724644677
noncomputable def c4253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80f10fc4cfc00c03f030f0ffc
noncomputable def c4253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffffe0fcc3fef0f8cfef3f8ffe
noncomputable def c4253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4253tl c4253tr
noncomputable def c4253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4253t⟩
theorem c4253tl_closed : every (GhostNGram.checkLocal c4253M c4253S 1) c4253tl.values = true := by
  decide +kernel
theorem c4253tr_closed : every (GhostNGram.checkLocal c4253M c4253S 1) c4253tr.values = true := by
  decide +kernel
theorem c4253t_closed : every (GhostNGram.checkLocal c4253M c4253S 1) c4253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4253tl c4253tr (by decide +kernel) c4253tl_closed c4253tr_closed
noncomputable def c4253 : VerifiedNonhalting4 := ⟨c4253M,
  GhostNGram.check_neverHalts c4253M c4253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4253t_closed)⟩
noncomputable def c4254M : Machine 4 := unpackMachine4 17788644677
noncomputable def c4254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffffe0fcc3fe33fbcfe3ff83f20fc7c323ff003030f0cfc03c7c3e
noncomputable def c4254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4254t⟩
theorem c4254t_closed : every (GhostNGram.checkLocal c4254M c4254S 1) c4254t.values = true := by
  decide +kernel
noncomputable def c4254 : VerifiedNonhalting4 := ⟨c4254M,
  GhostNGram.check_neverHalts c4254M c4254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4254t_closed)⟩
noncomputable def c4255M : Machine 4 := unpackMachine4 18051092677
noncomputable def c4255tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x162cdfbb90b18b37eee48e5e0033760b18cb7eec48c632dfbb123978072dd8000b2dfbb10b1c8072da08c7201cb681f628000180000000006032828000180000a0001630058cb7eec4
noncomputable def c4255tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb1c8e5bf3d8c72396fcf4b1c819bf3d8e50000e4572fb00039158c72066fcf72fb00002810000000ca06318cb7eee401632dfbb90b18cb7eee48e500000a072fb000060d
noncomputable def c4255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411812351716) c4255tll c4255tlr
noncomputable def c4255trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8e5e000ed2cb18819bcd7000a001e2bcb1c80004030162000327e3978000b332c7a396ebea31e819bafa017a396ebe805580003822c62396fd963188e5bf652c7a066ebea31e8e5bafa
noncomputable def c4255trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb18cb758f78c632dd63dc002cb758f72c62cdd63de318b3758f701632dd63dcb1c80727ef8c7201c9fbe3188e5bcd70162396f35cb188e5bcd78c720031fbc058b3758f7
noncomputable def c4255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411760041175) c4255trl c4255trr
noncomputable def c4255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23771594597) c4255tl c4255tr
noncomputable def c4255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x72d819b00e400300018000), (unpackWindows 10 3 5 0x231c9639cbed18c4b1880b18e5f1ca00028000), c4255t⟩
theorem c4255tll_closed : every (GhostNGram.checkLocal c4255M c4255S 2) c4255tll.values = true := by
  decide +kernel
theorem c4255tlr_closed : every (GhostNGram.checkLocal c4255M c4255S 2) c4255tlr.values = true := by
  decide +kernel
theorem c4255tl_closed : every (GhostNGram.checkLocal c4255M c4255S 2) c4255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411812351716) c4255tll c4255tlr (by decide +kernel) c4255tll_closed c4255tlr_closed
theorem c4255trl_closed : every (GhostNGram.checkLocal c4255M c4255S 2) c4255trl.values = true := by
  decide +kernel
theorem c4255trr_closed : every (GhostNGram.checkLocal c4255M c4255S 2) c4255trr.values = true := by
  decide +kernel
theorem c4255tr_closed : every (GhostNGram.checkLocal c4255M c4255S 2) c4255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411760041175) c4255trl c4255trr (by decide +kernel) c4255trl_closed c4255trr_closed
theorem c4255t_closed : every (GhostNGram.checkLocal c4255M c4255S 2) c4255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23771594597) c4255tl c4255tr (by decide +kernel) c4255tl_closed c4255tr_closed
noncomputable def c4255 : VerifiedNonhalting4 := ⟨c4255M,
  GhostNGram.check_neverHalts c4255M c4255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4255t_closed)⟩
noncomputable def c4256M : Machine 4 := unpackMachine4 18051108677
noncomputable def c4256tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf332fcccbc0cd3c0cbf032f00c400f1000c330300c0f3c00d
noncomputable def c4256tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcffff3fcf0fffc3fc3cff3ccfff33ffc30cf03ffc0fc30ff
noncomputable def c4256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258051) c4256tl c4256tr
noncomputable def c4256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c4256t⟩
theorem c4256tl_closed : every (GhostNGram.checkLocal c4256M c4256S 2) c4256tl.values = true := by
  decide +kernel
theorem c4256tr_closed : every (GhostNGram.checkLocal c4256M c4256S 2) c4256tr.values = true := by
  decide +kernel
theorem c4256t_closed : every (GhostNGram.checkLocal c4256M c4256S 2) c4256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258051) c4256tl c4256tr (by decide +kernel) c4256tl_closed c4256tr_closed
noncomputable def c4256 : VerifiedNonhalting4 := ⟨c4256M,
  GhostNGram.check_neverHalts c4256M c4256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4256t_closed)⟩
noncomputable def c4257M : Machine 4 := unpackMachine4 18051116677
noncomputable def c4257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f1033703100c0c3030f00f1
noncomputable def c4257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcf03f00c303cc0ff03
noncomputable def c4257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4257tl c4257tr
noncomputable def c4257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4257t⟩
theorem c4257tl_closed : every (GhostNGram.checkLocal c4257M c4257S 1) c4257tl.values = true := by
  decide +kernel
theorem c4257tr_closed : every (GhostNGram.checkLocal c4257M c4257S 1) c4257tr.values = true := by
  decide +kernel
theorem c4257t_closed : every (GhostNGram.checkLocal c4257M c4257S 1) c4257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4257tl c4257tr (by decide +kernel) c4257tl_closed c4257tr_closed
noncomputable def c4257 : VerifiedNonhalting4 := ⟨c4257M,
  GhostNGram.check_neverHalts c4257M c4257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4257t_closed)⟩
noncomputable def c4258M : Machine 4 := unpackMachine4 18051188677
noncomputable def c4258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfcb3fdc3f43fdf0c80f1c3c4c3c00c0c30c0c40fd
noncomputable def c4258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcffcfc3ff0c3c3ffcbc03cf0fc3f
noncomputable def c4258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4258tl c4258tr
noncomputable def c4258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4258t⟩
theorem c4258tl_closed : every (GhostNGram.checkLocal c4258M c4258S 1) c4258tl.values = true := by
  decide +kernel
theorem c4258tr_closed : every (GhostNGram.checkLocal c4258M c4258S 1) c4258tr.values = true := by
  decide +kernel
theorem c4258t_closed : every (GhostNGram.checkLocal c4258M c4258S 1) c4258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4258tl c4258tr (by decide +kernel) c4258tl_closed c4258tr_closed
noncomputable def c4258 : VerifiedNonhalting4 := ⟨c4258M,
  GhostNGram.check_neverHalts c4258M c4258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4258t_closed)⟩
noncomputable def c4259M : Machine 4 := unpackMachine4 18051196677
noncomputable def c4259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f703100c0c3030f00f1
noncomputable def c4259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcfc3f00c3c3cf0ffc3
noncomputable def c4259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4259tl c4259tr
noncomputable def c4259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4259t⟩
theorem c4259tl_closed : every (GhostNGram.checkLocal c4259M c4259S 1) c4259tl.values = true := by
  decide +kernel
theorem c4259tr_closed : every (GhostNGram.checkLocal c4259M c4259S 1) c4259tr.values = true := by
  decide +kernel
theorem c4259t_closed : every (GhostNGram.checkLocal c4259M c4259S 1) c4259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4259tl c4259tr (by decide +kernel) c4259tl_closed c4259tr_closed
noncomputable def c4259 : VerifiedNonhalting4 := ⟨c4259M,
  GhostNGram.check_neverHalts c4259M c4259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4259t_closed)⟩
noncomputable def c4260M : Machine 4 := unpackMachine4 18371092677
noncomputable def c4260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30ffc32f00fc3ff0340f13034c3c00c003cf0f0c32
noncomputable def c4260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c4260t⟩
theorem c4260t_closed : every (GhostNGram.checkLocal c4260M c4260S 1) c4260t.values = true := by
  decide +kernel
noncomputable def c4260 : VerifiedNonhalting4 := ⟨c4260M,
  GhostNGram.check_neverHalts c4260M c4260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4260t_closed)⟩
noncomputable def c4261M : Machine 4 := unpackMachine4 18454244677
noncomputable def c4261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30ffc0ef00fc3ff0c80f130c8c3c00c003cf0f0c0e
noncomputable def c4261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c4261t⟩
theorem c4261t_closed : every (GhostNGram.checkLocal c4261M c4261S 1) c4261t.values = true := by
  decide +kernel
noncomputable def c4261 : VerifiedNonhalting4 := ⟨c4261M,
  GhostNGram.check_neverHalts c4261M c4261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4261t_closed)⟩
noncomputable def c4262M : Machine 4 := unpackMachine4 18486244677
noncomputable def c4262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc0330fbc3ef0ffcfc03c40fc00c0c3c33f3c32
noncomputable def c4262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c4262t⟩
theorem c4262t_closed : every (GhostNGram.checkLocal c4262M c4262S 1) c4262t.values = true := by
  decide +kernel
noncomputable def c4262 : VerifiedNonhalting4 := ⟨c4262M,
  GhostNGram.check_neverHalts c4262M c4262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4262t_closed)⟩
noncomputable def c4263M : Machine 4 := unpackMachine4 18627092677
noncomputable def c4263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdfcf00f1333433c00c3c3030f0f3c
noncomputable def c4263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f33cbcf2f0cccff
noncomputable def c4263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4263tl c4263tr
noncomputable def c4263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4263t⟩
theorem c4263tl_closed : every (GhostNGram.checkLocal c4263M c4263S 1) c4263tl.values = true := by
  decide +kernel
theorem c4263tr_closed : every (GhostNGram.checkLocal c4263M c4263S 1) c4263tr.values = true := by
  decide +kernel
theorem c4263t_closed : every (GhostNGram.checkLocal c4263M c4263S 1) c4263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4263tl c4263tr (by decide +kernel) c4263tl_closed c4263tr_closed
noncomputable def c4263 : VerifiedNonhalting4 := ⟨c4263M,
  GhostNGram.check_neverHalts c4263M c4263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4263t_closed)⟩
noncomputable def c4264M : Machine 4 := unpackMachine4 18627116677
noncomputable def c4264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccdf337c3c00c3c3030f00f1
noncomputable def c4264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fff3f33fc33f33cfcf3f0fcf3f
noncomputable def c4264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c4264tl c4264tr
noncomputable def c4264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4264t⟩
theorem c4264tl_closed : every (GhostNGram.checkLocal c4264M c4264S 1) c4264tl.values = true := by
  decide +kernel
theorem c4264tr_closed : every (GhostNGram.checkLocal c4264M c4264S 1) c4264tr.values = true := by
  decide +kernel
theorem c4264t_closed : every (GhostNGram.checkLocal c4264M c4264S 1) c4264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c4264tl c4264tr (by decide +kernel) c4264tl_closed c4264tr_closed
noncomputable def c4264 : VerifiedNonhalting4 := ⟨c4264M,
  GhostNGram.check_neverHalts c4264M c4264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4264t_closed)⟩
noncomputable def c4265M : Machine 4 := unpackMachine4 18627196677
noncomputable def c4265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff0c8cfdf3f4c3c00c3c3003c7c33
noncomputable def c4265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4265t⟩
theorem c4265t_closed : every (GhostNGram.checkLocal c4265M c4265S 1) c4265t.values = true := by
  decide +kernel
noncomputable def c4265 : VerifiedNonhalting4 := ⟨c4265M,
  GhostNGram.check_neverHalts c4265M c4265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4265t_closed)⟩
noncomputable def c4266M : Machine 4 := unpackMachine4 18691092677
noncomputable def c4266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337c3103c4ccd0cf0f3c00c3c3030f3f3c
noncomputable def c4266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f33cbcf2f0cccff
noncomputable def c4266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4266tl c4266tr
noncomputable def c4266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4266t⟩
theorem c4266tl_closed : every (GhostNGram.checkLocal c4266M c4266S 1) c4266tl.values = true := by
  decide +kernel
theorem c4266tr_closed : every (GhostNGram.checkLocal c4266M c4266S 1) c4266tr.values = true := by
  decide +kernel
theorem c4266t_closed : every (GhostNGram.checkLocal c4266M c4266S 1) c4266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4266tl c4266tr (by decide +kernel) c4266tl_closed c4266tr_closed
noncomputable def c4266 : VerifiedNonhalting4 := ⟨c4266M,
  GhostNGram.check_neverHalts c4266M c4266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4266t_closed)⟩
noncomputable def c4267M : Machine 4 := unpackMachine4 18691116677
noncomputable def c4267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f034ccdf337c3100c3c3030f00f1
noncomputable def c4267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3cfff3f33ffc3f33cfcf330fc33f
noncomputable def c4267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c4267tl c4267tr
noncomputable def c4267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4267t⟩
theorem c4267tl_closed : every (GhostNGram.checkLocal c4267M c4267S 1) c4267tl.values = true := by
  decide +kernel
theorem c4267tr_closed : every (GhostNGram.checkLocal c4267M c4267S 1) c4267tr.values = true := by
  decide +kernel
theorem c4267t_closed : every (GhostNGram.checkLocal c4267M c4267S 1) c4267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c4267tl c4267tr (by decide +kernel) c4267tl_closed c4267tr_closed
noncomputable def c4267 : VerifiedNonhalting4 := ⟨c4267M,
  GhostNGram.check_neverHalts c4267M c4267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4267t_closed)⟩
noncomputable def c4268M : Machine 4 := unpackMachine4 18691196677
noncomputable def c4268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff3f40f133f4c3c00c3c30f0c7c32
noncomputable def c4268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4268t⟩
theorem c4268t_closed : every (GhostNGram.checkLocal c4268M c4268S 1) c4268t.values = true := by
  decide +kernel
noncomputable def c4268 : VerifiedNonhalting4 := ⟨c4268M,
  GhostNGram.check_neverHalts c4268M c4268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4268t_closed)⟩
noncomputable def c4269M : Machine 4 := unpackMachine4 18972644677
noncomputable def c4269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3bcf2ffcbc320fc4032fccbffcf3f0ffc3cf00300fc0c3c33f00f1
noncomputable def c4269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3fffcfc3f33fc0f3f0cff33f33bc0e3c3bf0eff3bcf3
noncomputable def c4269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4269tl c4269tr
noncomputable def c4269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4269t⟩
theorem c4269tl_closed : every (GhostNGram.checkLocal c4269M c4269S 1) c4269tl.values = true := by
  decide +kernel
theorem c4269tr_closed : every (GhostNGram.checkLocal c4269M c4269S 1) c4269tr.values = true := by
  decide +kernel
theorem c4269t_closed : every (GhostNGram.checkLocal c4269M c4269S 1) c4269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4269tl c4269tr (by decide +kernel) c4269tl_closed c4269tr_closed
noncomputable def c4269 : VerifiedNonhalting4 := ⟨c4269M,
  GhostNGram.check_neverHalts c4269M c4269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4269t_closed)⟩
noncomputable def c4270M : Machine 4 := unpackMachine4 19004644677
noncomputable def c4270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80f10fc7c3233f3cfc00c03f030f0ffc
noncomputable def c4270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc3f3f0fccff3ffbffe33fbcfe0ffbc33
noncomputable def c4270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4270tl c4270tr
noncomputable def c4270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4270t⟩
theorem c4270tl_closed : every (GhostNGram.checkLocal c4270M c4270S 1) c4270tl.values = true := by
  decide +kernel
theorem c4270tr_closed : every (GhostNGram.checkLocal c4270M c4270S 1) c4270tr.values = true := by
  decide +kernel
theorem c4270t_closed : every (GhostNGram.checkLocal c4270M c4270S 1) c4270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4270tl c4270tr (by decide +kernel) c4270tl_closed c4270tr_closed
noncomputable def c4270 : VerifiedNonhalting4 := ⟨c4270M,
  GhostNGram.check_neverHalts c4270M c4270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4270t_closed)⟩
noncomputable def c4271M : Machine 4 := unpackMachine4 19011092677
noncomputable def c4271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c4ccdf334f3c00c0c3c0cf3f3c
noncomputable def c4271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3cbc33f0ffcff
noncomputable def c4271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4271tl c4271tr
noncomputable def c4271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4271t⟩
theorem c4271tl_closed : every (GhostNGram.checkLocal c4271M c4271S 1) c4271tl.values = true := by
  decide +kernel
theorem c4271tr_closed : every (GhostNGram.checkLocal c4271M c4271S 1) c4271tr.values = true := by
  decide +kernel
theorem c4271t_closed : every (GhostNGram.checkLocal c4271M c4271S 1) c4271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4271tl c4271tr (by decide +kernel) c4271tl_closed c4271tr_closed
noncomputable def c4271 : VerifiedNonhalting4 := ⟨c4271M,
  GhostNGram.check_neverHalts c4271M c4271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4271t_closed)⟩
noncomputable def c4272M : Machine 4 := unpackMachine4 19011116677
noncomputable def c4272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcbc33fccbfcdf0cbcf20f34ccdf334f3c00c0c3c03c4fcd
noncomputable def c4272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3cfff3ff3ffff3f0ffcf3fccccf33fcc33f
noncomputable def c4272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c4272tl c4272tr
noncomputable def c4272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4272t⟩
theorem c4272tl_closed : every (GhostNGram.checkLocal c4272M c4272S 1) c4272tl.values = true := by
  decide +kernel
theorem c4272tr_closed : every (GhostNGram.checkLocal c4272M c4272S 1) c4272tr.values = true := by
  decide +kernel
theorem c4272t_closed : every (GhostNGram.checkLocal c4272M c4272S 1) c4272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c4272tl c4272tr (by decide +kernel) c4272tl_closed c4272tr_closed
noncomputable def c4272 : VerifiedNonhalting4 := ⟨c4272M,
  GhostNGram.check_neverHalts c4272M c4272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4272t_closed)⟩
noncomputable def c4273M : Machine 4 := unpackMachine4 19011196677
noncomputable def c4273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffcfdf0c80f100c0c3c33f7c33
noncomputable def c4273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4273t⟩
theorem c4273t_closed : every (GhostNGram.checkLocal c4273M c4273S 1) c4273t.values = true := by
  decide +kernel
noncomputable def c4273 : VerifiedNonhalting4 := ⟨c4273M,
  GhostNGram.check_neverHalts c4273M c4273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4273t_closed)⟩
noncomputable def c4274M : Machine 4 := unpackMachine4 19094244677
noncomputable def c4274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203c7c3233c8f3c00c0c3c0cf3f3c
noncomputable def c4274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff33bc33f0ffcff
noncomputable def c4274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c4274tl c4274tr
noncomputable def c4274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4274t⟩
theorem c4274tl_closed : every (GhostNGram.checkLocal c4274M c4274S 1) c4274tl.values = true := by
  decide +kernel
theorem c4274tr_closed : every (GhostNGram.checkLocal c4274M c4274S 1) c4274tr.values = true := by
  decide +kernel
theorem c4274t_closed : every (GhostNGram.checkLocal c4274M c4274S 1) c4274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c4274tl c4274tr (by decide +kernel) c4274tl_closed c4274tr_closed
noncomputable def c4274 : VerifiedNonhalting4 := ⟨c4274M,
  GhostNGram.check_neverHalts c4274M c4274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4274t_closed)⟩
noncomputable def c4275M : Machine 4 := unpackMachine4 19126244677
noncomputable def c4275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3333fbcfef0ffffc03c43fc00c0c3c3ff3c32
noncomputable def c4275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4275t⟩
theorem c4275t_closed : every (GhostNGram.checkLocal c4275M c4275S 1) c4275t.values = true := by
  decide +kernel
noncomputable def c4275 : VerifiedNonhalting4 := ⟨c4275M,
  GhostNGram.check_neverHalts c4275M c4275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4275t_closed)⟩
noncomputable def c4276M : Machine 4 := unpackMachine4 20489508677
noncomputable def c4276t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ff3c33800ff3c0cbc00d0c0c830ce03fc433fc003c4303c000c003f000ff0c00d
noncomputable def c4276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c4276t⟩
theorem c4276t_closed : every (GhostNGram.checkLocal c4276M c4276S 2) c4276t.values = true := by
  decide +kernel
noncomputable def c4276 : VerifiedNonhalting4 := ⟨c4276M,
  GhostNGram.check_neverHalts c4276M c4276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4276t_closed)⟩
noncomputable def c4277M : Machine 4 := unpackMachine4 20489588677
noncomputable def c4277tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c40ffc0fff003fc000c00ff00c0f033fc
noncomputable def c4277tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ff7c3fd33ff7c0fd300f7c03d303f4c3fd
noncomputable def c4277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c4277tll c4277tlr
noncomputable def c4277trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c338fff20c338f3f20c3c8f0f20cfc83ff2
noncomputable def c4277trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc33ff03ffc30ff3cf383fce3ff3803ff
noncomputable def c4277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c4277trl c4277trr
noncomputable def c4277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c4277tl c4277tr
noncomputable def c4277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4277t⟩
theorem c4277tll_closed : every (GhostNGram.checkLocal c4277M c4277S 2) c4277tll.values = true := by
  decide +kernel
theorem c4277tlr_closed : every (GhostNGram.checkLocal c4277M c4277S 2) c4277tlr.values = true := by
  decide +kernel
theorem c4277tl_closed : every (GhostNGram.checkLocal c4277M c4277S 2) c4277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c4277tll c4277tlr (by decide +kernel) c4277tll_closed c4277tlr_closed
theorem c4277trl_closed : every (GhostNGram.checkLocal c4277M c4277S 2) c4277trl.values = true := by
  decide +kernel
theorem c4277trr_closed : every (GhostNGram.checkLocal c4277M c4277S 2) c4277trr.values = true := by
  decide +kernel
theorem c4277tr_closed : every (GhostNGram.checkLocal c4277M c4277S 2) c4277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c4277trl c4277trr (by decide +kernel) c4277trl_closed c4277trr_closed
theorem c4277t_closed : every (GhostNGram.checkLocal c4277M c4277S 2) c4277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c4277tl c4277tr (by decide +kernel) c4277tl_closed c4277tr_closed
noncomputable def c4277 : VerifiedNonhalting4 := ⟨c4277M,
  GhostNGram.check_neverHalts c4277M c4277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4277t_closed)⟩
noncomputable def c4278M : Machine 4 := unpackMachine4 20556644677
noncomputable def c4278tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff0303c00ff303fc30fc3c3f0000c003f0c0fc3003c
noncomputable def c4278tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff1c03c40ff1c3fc7f3fc0cff333fc3cff000f1
noncomputable def c4278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246780) c4278tll c4278tlr
noncomputable def c4278trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00e0c0c8f0323003bfff10ffc73ff13ffc70032
noncomputable def c4278trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ff003ff00ff0c3fcc0c3cc338f0cefc33bc0c3
noncomputable def c4278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c4278trl c4278trr
noncomputable def c4278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c4278tl c4278tr
noncomputable def c4278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4278t⟩
theorem c4278tll_closed : every (GhostNGram.checkLocal c4278M c4278S 2) c4278tll.values = true := by
  decide +kernel
theorem c4278tlr_closed : every (GhostNGram.checkLocal c4278M c4278S 2) c4278tlr.values = true := by
  decide +kernel
theorem c4278tl_closed : every (GhostNGram.checkLocal c4278M c4278S 2) c4278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246780) c4278tll c4278tlr (by decide +kernel) c4278tll_closed c4278tlr_closed
theorem c4278trl_closed : every (GhostNGram.checkLocal c4278M c4278S 2) c4278trl.values = true := by
  decide +kernel
theorem c4278trr_closed : every (GhostNGram.checkLocal c4278M c4278S 2) c4278trr.values = true := by
  decide +kernel
theorem c4278tr_closed : every (GhostNGram.checkLocal c4278M c4278S 2) c4278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c4278trl c4278trr (by decide +kernel) c4278trl_closed c4278trr_closed
theorem c4278t_closed : every (GhostNGram.checkLocal c4278M c4278S 2) c4278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c4278tl c4278tr (by decide +kernel) c4278tl_closed c4278tr_closed
noncomputable def c4278 : VerifiedNonhalting4 := ⟨c4278M,
  GhostNGram.check_neverHalts c4278M c4278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4278t_closed)⟩
noncomputable def c4279M : Machine 4 := unpackMachine4 20684644677
noncomputable def c4279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccff333800ec0380c300c80f1c3c43fc00c0c3ccff3c32
noncomputable def c4279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4279t⟩
theorem c4279t_closed : every (GhostNGram.checkLocal c4279M c4279S 1) c4279t.values = true := by
  decide +kernel
noncomputable def c4279 : VerifiedNonhalting4 := ⟨c4279M,
  GhostNGram.check_neverHalts c4279M c4279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4279t_closed)⟩
noncomputable def c4280M : Machine 4 := unpackMachine4 21004644677
noncomputable def c4280tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b670000382036c0001c7800000032810001158ca040548000382000b28ad23000000eb694000000006000004a2b180000a00012300004a2b694
noncomputable def c4280tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xdb56b27464d9c001eb28a9b1eb2746036c7ac9d18a9b56b2746001b5946cb8a9b00f274601527946cb80069e51b2e01535946cb80db00f2746
noncomputable def c4280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1744861998) c4280tll c4280tlr
noncomputable def c4280trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x54d6b28da001b5aca36800680f28da01527aca3680069eb28da6d9c7ad6b2936756b5aca4d9c03d6b29b6700f5aca4d9c7ad6b29b6756b5aca
noncomputable def c4280trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x36d5ad64eca9b1eb593b036c7ad64eca9b56b593b036c001e4eca9b00f593b000b594569c0001e515b7000159456dc0db00f593b
noncomputable def c4280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671118759) c4280trl c4280trr
noncomputable def c4280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1883074755274) c4280tl c4280tr
noncomputable def c4280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x15ad4f5a80f5ad647ac807956513ca328ac0038000), (unpackWindows 6 3 5 0xdb1536001a02a40028000), c4280t⟩
theorem c4280tll_closed : every (GhostNGram.checkLocal c4280M c4280S 2) c4280tll.values = true := by
  decide +kernel
theorem c4280tlr_closed : every (GhostNGram.checkLocal c4280M c4280S 2) c4280tlr.values = true := by
  decide +kernel
theorem c4280tl_closed : every (GhostNGram.checkLocal c4280M c4280S 2) c4280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1744861998) c4280tll c4280tlr (by decide +kernel) c4280tll_closed c4280tlr_closed
theorem c4280trl_closed : every (GhostNGram.checkLocal c4280M c4280S 2) c4280trl.values = true := by
  decide +kernel
theorem c4280trr_closed : every (GhostNGram.checkLocal c4280M c4280S 2) c4280trr.values = true := by
  decide +kernel
theorem c4280tr_closed : every (GhostNGram.checkLocal c4280M c4280S 2) c4280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671118759) c4280trl c4280trr (by decide +kernel) c4280trl_closed c4280trr_closed
theorem c4280t_closed : every (GhostNGram.checkLocal c4280M c4280S 2) c4280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1883074755274) c4280tl c4280tr (by decide +kernel) c4280tl_closed c4280tr_closed
noncomputable def c4280 : VerifiedNonhalting4 := ⟨c4280M,
  GhostNGram.check_neverHalts c4280M c4280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4280t_closed)⟩
noncomputable def c4281M : Machine 4 := unpackMachine4 21068644677
noncomputable def c4281tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf30c8f032c30cb0032003c403f1f00c83cfc0c3f00cfc0c0f00030003c00cf00f0f003fc
noncomputable def c4281tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3f2c0fc8c3f2333cbc0f2c33cbccf2c03cbcf323fcc8f332c0ccbc332c3cc8c0f2
noncomputable def c4281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c4281tll c4281tlr
noncomputable def c4281trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0c3cce0cc0cff0e33c383f0e0c338330e3f038c30e3c038cff2f3fc8c00e33038f30e
noncomputable def c4281trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cff0fcfc30ff0ccfcffc3030fc0f3f33f0c33c33cf0cfcc33c30cccc330f0c3fc3
noncomputable def c4281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49347) c4281trl c4281trr
noncomputable def c4281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200690) c4281tl c4281tr
noncomputable def c4281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c4281t⟩
theorem c4281tll_closed : every (GhostNGram.checkLocal c4281M c4281S 2) c4281tll.values = true := by
  decide +kernel
theorem c4281tlr_closed : every (GhostNGram.checkLocal c4281M c4281S 2) c4281tlr.values = true := by
  decide +kernel
theorem c4281tl_closed : every (GhostNGram.checkLocal c4281M c4281S 2) c4281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c4281tll c4281tlr (by decide +kernel) c4281tll_closed c4281tlr_closed
theorem c4281trl_closed : every (GhostNGram.checkLocal c4281M c4281S 2) c4281trl.values = true := by
  decide +kernel
theorem c4281trr_closed : every (GhostNGram.checkLocal c4281M c4281S 2) c4281trr.values = true := by
  decide +kernel
theorem c4281tr_closed : every (GhostNGram.checkLocal c4281M c4281S 2) c4281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49347) c4281trl c4281trr (by decide +kernel) c4281trl_closed c4281trr_closed
theorem c4281t_closed : every (GhostNGram.checkLocal c4281M c4281S 2) c4281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200690) c4281tl c4281tr (by decide +kernel) c4281tl_closed c4281tr_closed
noncomputable def c4281 : VerifiedNonhalting4 := ⟨c4281M,
  GhostNGram.check_neverHalts c4281M c4281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4281t_closed)⟩
noncomputable def c4282M : Machine 4 := unpackMachine4 21196644677
noncomputable def c4282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f333fcccef0cb00e03cc0f1c3c43fc00c0c3ccff0032
noncomputable def c4282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4282t⟩
theorem c4282t_closed : every (GhostNGram.checkLocal c4282M c4282S 1) c4282t.values = true := by
  decide +kernel
noncomputable def c4282 : VerifiedNonhalting4 := ⟨c4282M,
  GhostNGram.check_neverHalts c4282M c4282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4282t_closed)⟩
noncomputable def c4283M : Machine 4 := unpackMachine4 21324644677
noncomputable def c4283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032f0c80f1c3c4032cff0ffc00c0c3c0ff3ffc
noncomputable def c4283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fccf3f3cccfff3380f3303bc0e333b0f3
noncomputable def c4283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c4283tl c4283tr
noncomputable def c4283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4283t⟩
theorem c4283tl_closed : every (GhostNGram.checkLocal c4283M c4283S 1) c4283tl.values = true := by
  decide +kernel
theorem c4283tr_closed : every (GhostNGram.checkLocal c4283M c4283S 1) c4283tr.values = true := by
  decide +kernel
theorem c4283t_closed : every (GhostNGram.checkLocal c4283M c4283S 1) c4283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c4283tl c4283tr (by decide +kernel) c4283tl_closed c4283tr_closed
noncomputable def c4283 : VerifiedNonhalting4 := ⟨c4283M,
  GhostNGram.check_neverHalts c4283M c4283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4283t_closed)⟩
noncomputable def c4284M : Machine 4 := unpackMachine4 21388644677
noncomputable def c4284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb03203c4ffcfff30f10ff0cfcf3f00fc00c0c3cc3f33fc
noncomputable def c4284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3f33cfcf3f0ffcce03cfc0ec038c0e333b0f3
noncomputable def c4284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4284tl c4284tr
noncomputable def c4284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4284t⟩
theorem c4284tl_closed : every (GhostNGram.checkLocal c4284M c4284S 1) c4284tl.values = true := by
  decide +kernel
theorem c4284tr_closed : every (GhostNGram.checkLocal c4284M c4284S 1) c4284tr.values = true := by
  decide +kernel
theorem c4284t_closed : every (GhostNGram.checkLocal c4284M c4284S 1) c4284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4284tl c4284tr (by decide +kernel) c4284tl_closed c4284tr_closed
noncomputable def c4284 : VerifiedNonhalting4 := ⟨c4284M,
  GhostNGram.check_neverHalts c4284M c4284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4284t_closed)⟩
noncomputable def c4285M : Machine 4 := unpackMachine4 21644644677
noncomputable def c4285tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x68007b2eb3a80001c780db000071e6d9c0000e080548000382751c0000e0a8ea000071e0000000ca0400000eb694000138ada50002800048c000000006000004e2b180000b38ad2300004563281
noncomputable def c4285tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4d9c001e939b670007a4e036d38cdd1acea4e337462a6d38cdd19d470007a4e036c03cdd1acea00f37462a6c03cdd18006c671b2e001a79c6cb8054c671b2ea3a803cdd1a8ea4e33746
noncomputable def c4285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22714719022) c4285tll c4285tlr
noncomputable def c4285trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15338ce368006ce338da6d9d38ce349d474e338d24d9d38ce34800680f38da4d9c03ce349b674671a4e751c03ce349d474671a4e4d9c79c6939b671e71a4e4d9d19c6939b6700f38d2
noncomputable def c4285trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a6d19c66ec0db46719bba3a919c66eca9b1e719bb036c79c66eecea46719bba3a879c66eecea00079bb036c001e6ec00046715b7000b19c569c0001e715b7a3a8001e6eecea1e719bb
noncomputable def c4285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671118759) c4285trl c4285trr
noncomputable def c4285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2011955665486) c4285tl c4285tr
noncomputable def c4285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x138cc079c6713ce338ac0038000), (unpackWindows 11 3 5 0x6d8a9b59d4a3a8db393673a8e001a02a40028000), c4285t⟩
theorem c4285tll_closed : every (GhostNGram.checkLocal c4285M c4285S 2) c4285tll.values = true := by
  decide +kernel
theorem c4285tlr_closed : every (GhostNGram.checkLocal c4285M c4285S 2) c4285tlr.values = true := by
  decide +kernel
theorem c4285tl_closed : every (GhostNGram.checkLocal c4285M c4285S 2) c4285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22714719022) c4285tll c4285tlr (by decide +kernel) c4285tll_closed c4285tlr_closed
theorem c4285trl_closed : every (GhostNGram.checkLocal c4285M c4285S 2) c4285trl.values = true := by
  decide +kernel
theorem c4285trr_closed : every (GhostNGram.checkLocal c4285M c4285S 2) c4285trr.values = true := by
  decide +kernel
theorem c4285tr_closed : every (GhostNGram.checkLocal c4285M c4285S 2) c4285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671118759) c4285trl c4285trr (by decide +kernel) c4285trl_closed c4285trr_closed
theorem c4285t_closed : every (GhostNGram.checkLocal c4285M c4285S 2) c4285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2011955665486) c4285tl c4285tr (by decide +kernel) c4285tl_closed c4285tr_closed
noncomputable def c4285 : VerifiedNonhalting4 := ⟨c4285M,
  GhostNGram.check_neverHalts c4285M c4285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4285t_closed)⟩
noncomputable def c4286M : Machine 4 := unpackMachine4 21708644677
noncomputable def c4286tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15278c68b80da000071e001a001e8ba529000071e949c0000e09b470000382a4a40001c780004563281000118ada500000003281000b18ad2300000000180000118ac600002800048c000003ada500548000382
noncomputable def c4286tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6d2478c651a9291e319464d2478c65180da00f19466d2403c6518a9a00f194694a478c651a92900f19466d24001e51a52900f1946a4a4001e518054c631a2e001b18c68ba52900079464d24001e51934900f1946
noncomputable def c4286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1776491054) c4286tll c4286tlr
noncomputable def c4286trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa4a403c632c0da00078bb94a403c632e52900078bb000078c56dc00046315b7a4a4001e2ec00280075a72a6918c65180da46319464d2518c65180da1e3194694a518c651a92946319466d2518c6518002c6315a7
noncomputable def c4286trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1b18c634c00680f18d3015318c634ca9a46318cb4d2518c632db4946318cb036918c632e52946318cb2a6878c632c0da1e318cb4d2478c632db4900f18cb94a478c632e9291e318cb6d2478c632e92946318cb
noncomputable def c4286tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1325266835659) c4286trl c4286trr
noncomputable def c4286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728565487942) c4286tl c4286tr
noncomputable def c4286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x23189e3101e318ac0038000), (unpackWindows 10 3 5 0xda15346d249a4a9294a52001a02a40028000), c4286t⟩
theorem c4286tll_closed : every (GhostNGram.checkLocal c4286M c4286S 2) c4286tll.values = true := by
  decide +kernel
theorem c4286tlr_closed : every (GhostNGram.checkLocal c4286M c4286S 2) c4286tlr.values = true := by
  decide +kernel
theorem c4286tl_closed : every (GhostNGram.checkLocal c4286M c4286S 2) c4286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1776491054) c4286tll c4286tlr (by decide +kernel) c4286tll_closed c4286tlr_closed
theorem c4286trl_closed : every (GhostNGram.checkLocal c4286M c4286S 2) c4286trl.values = true := by
  decide +kernel
theorem c4286trr_closed : every (GhostNGram.checkLocal c4286M c4286S 2) c4286trr.values = true := by
  decide +kernel
theorem c4286tr_closed : every (GhostNGram.checkLocal c4286M c4286S 2) c4286tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1325266835659) c4286trl c4286trr (by decide +kernel) c4286trl_closed c4286trr_closed
theorem c4286t_closed : every (GhostNGram.checkLocal c4286M c4286S 2) c4286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728565487942) c4286tl c4286tr (by decide +kernel) c4286tl_closed c4286tr_closed
noncomputable def c4286 : VerifiedNonhalting4 := ⟨c4286M,
  GhostNGram.check_neverHalts c4286M c4286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4286t_closed)⟩
noncomputable def c4287M : Machine 4 := unpackMachine4 20495860677
noncomputable def c4287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0fccfff0c80cd0f34cce03c43fc00c4cf000c0c3030f000d
noncomputable def c4287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4287t⟩
theorem c4287t_closed : every (GhostNGram.checkLocal c4287M c4287S 1) c4287t.values = true := by
  decide +kernel
noncomputable def c4287 : VerifiedNonhalting4 := ⟨c4287M,
  GhostNGram.check_neverHalts c4287M c4287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4287t_closed)⟩
noncomputable def c4288M : Machine 4 := unpackMachine4 20495876677
noncomputable def c4288tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff03cfc00ff00ffc003f0000c030f03c3c033f0
noncomputable def c4288tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3403cd0cf3400f100ff033fc0fff00ff1
noncomputable def c4288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c4288tll c4288tlr
noncomputable def c4288trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc03ff00fcf3ce3c0c830ce3c338ffce
noncomputable def c4288trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ffc0fff33ffcc3fff03fc30ff00fffc3ff
noncomputable def c4288tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49407) c4288trl c4288trr
noncomputable def c4288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c4288tl c4288tr
noncomputable def c4288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4288t⟩
theorem c4288tll_closed : every (GhostNGram.checkLocal c4288M c4288S 2) c4288tll.values = true := by
  decide +kernel
theorem c4288tlr_closed : every (GhostNGram.checkLocal c4288M c4288S 2) c4288tlr.values = true := by
  decide +kernel
theorem c4288tl_closed : every (GhostNGram.checkLocal c4288M c4288S 2) c4288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c4288tll c4288tlr (by decide +kernel) c4288tll_closed c4288tlr_closed
theorem c4288trl_closed : every (GhostNGram.checkLocal c4288M c4288S 2) c4288trl.values = true := by
  decide +kernel
theorem c4288trr_closed : every (GhostNGram.checkLocal c4288M c4288S 2) c4288trr.values = true := by
  decide +kernel
theorem c4288tr_closed : every (GhostNGram.checkLocal c4288M c4288S 2) c4288tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49407) c4288trl c4288trr (by decide +kernel) c4288trl_closed c4288trr_closed
theorem c4288t_closed : every (GhostNGram.checkLocal c4288M c4288S 2) c4288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c4288tl c4288tr (by decide +kernel) c4288tl_closed c4288tr_closed
noncomputable def c4288 : VerifiedNonhalting4 := ⟨c4288M,
  GhostNGram.check_neverHalts c4288M c4288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4288t_closed)⟩
noncomputable def c4289M : Machine 4 := unpackMachine4 20495892677
noncomputable def c4289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c83fc03c43cd3fc0c3c00c033033c0f3c
noncomputable def c4289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fff0ff33ff3ff3f3b03ff3cbff2333b33f
noncomputable def c4289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c4289tl c4289tr
noncomputable def c4289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4289t⟩
theorem c4289tl_closed : every (GhostNGram.checkLocal c4289M c4289S 1) c4289tl.values = true := by
  decide +kernel
theorem c4289tr_closed : every (GhostNGram.checkLocal c4289M c4289S 1) c4289tr.values = true := by
  decide +kernel
theorem c4289t_closed : every (GhostNGram.checkLocal c4289M c4289S 1) c4289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c4289tl c4289tr (by decide +kernel) c4289tl_closed c4289tr_closed
noncomputable def c4289 : VerifiedNonhalting4 := ⟨c4289M,
  GhostNGram.check_neverHalts c4289M c4289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4289t_closed)⟩
noncomputable def c4290M : Machine 4 := unpackMachine4 20495900677
noncomputable def c4290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fccff3f3bc32333b03f03c43fc0cc4ff000c0cf030f03cd
noncomputable def c4290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4290t⟩
theorem c4290t_closed : every (GhostNGram.checkLocal c4290M c4290S 1) c4290t.values = true := by
  decide +kernel
noncomputable def c4290 : VerifiedNonhalting4 := ⟨c4290M,
  GhostNGram.check_neverHalts c4290M c4290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4290t_closed)⟩
noncomputable def c4291M : Machine 4 := unpackMachine4 20495940677
noncomputable def c4291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1f0f4ffcfff3c31f3c0c3c00c3c3033c03fc
noncomputable def c4291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffccec0fccfffff7c32f3f43fd3ff4cce
noncomputable def c4291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4291tl c4291tr
noncomputable def c4291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4291t⟩
theorem c4291tl_closed : every (GhostNGram.checkLocal c4291M c4291S 1) c4291tl.values = true := by
  decide +kernel
theorem c4291tr_closed : every (GhostNGram.checkLocal c4291M c4291S 1) c4291tr.values = true := by
  decide +kernel
theorem c4291t_closed : every (GhostNGram.checkLocal c4291M c4291S 1) c4291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4291tl c4291tr (by decide +kernel) c4291tl_closed c4291tr_closed
noncomputable def c4291 : VerifiedNonhalting4 := ⟨c4291M,
  GhostNGram.check_neverHalts c4291M c4291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4291t_closed)⟩
noncomputable def c4292M : Machine 4 := unpackMachine4 20495948677
noncomputable def c4292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc32333b03f0ff00f100c0cf030f03fd
noncomputable def c4292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4292t⟩
theorem c4292t_closed : every (GhostNGram.checkLocal c4292M c4292S 1) c4292t.values = true := by
  decide +kernel
noncomputable def c4292 : VerifiedNonhalting4 := ⟨c4292M,
  GhostNGram.check_neverHalts c4292M c4292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4292t_closed)⟩
noncomputable def c4293M : Machine 4 := unpackMachine4 20495956677
noncomputable def c4293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc32333b03f0ff00f100c0cf030f03fd
noncomputable def c4293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4293t⟩
theorem c4293t_closed : every (GhostNGram.checkLocal c4293M c4293S 1) c4293t.values = true := by
  decide +kernel
noncomputable def c4293 : VerifiedNonhalting4 := ⟨c4293M,
  GhostNGram.check_neverHalts c4293M c4293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4293t_closed)⟩
noncomputable def c4294M : Machine 4 := unpackMachine4 20495972677
noncomputable def c4294tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc00ff00ffc033f0000c030f03c3c0f3f0
noncomputable def c4294tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff40ff100ff43ffc00ff033fc03ff000f1
noncomputable def c4294tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c4294tll c4294tlr
noncomputable def c4294trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff38f3ce0ff38f0ce0fff4f0320c33833ce
noncomputable def c4294trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fffc3ff33ffc30fff00fcc0fff03fcc3ff
noncomputable def c4294tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49215) c4294trl c4294trr
noncomputable def c4294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c4294tl c4294tr
noncomputable def c4294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4294t⟩
theorem c4294tll_closed : every (GhostNGram.checkLocal c4294M c4294S 2) c4294tll.values = true := by
  decide +kernel
theorem c4294tlr_closed : every (GhostNGram.checkLocal c4294M c4294S 2) c4294tlr.values = true := by
  decide +kernel
theorem c4294tl_closed : every (GhostNGram.checkLocal c4294M c4294S 2) c4294tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c4294tll c4294tlr (by decide +kernel) c4294tll_closed c4294tlr_closed
theorem c4294trl_closed : every (GhostNGram.checkLocal c4294M c4294S 2) c4294trl.values = true := by
  decide +kernel
theorem c4294trr_closed : every (GhostNGram.checkLocal c4294M c4294S 2) c4294trr.values = true := by
  decide +kernel
theorem c4294tr_closed : every (GhostNGram.checkLocal c4294M c4294S 2) c4294tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49215) c4294trl c4294trr (by decide +kernel) c4294trl_closed c4294trr_closed
theorem c4294t_closed : every (GhostNGram.checkLocal c4294M c4294S 2) c4294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c4294tl c4294tr (by decide +kernel) c4294tl_closed c4294tr_closed
noncomputable def c4294 : VerifiedNonhalting4 := ⟨c4294M,
  GhostNGram.check_neverHalts c4294M c4294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4294t_closed)⟩
noncomputable def c4295M : Machine 4 := unpackMachine4 20495980677
noncomputable def c4295tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd0cff400f10cff03ffc03fc4fff00c0f0f0f0000c030f03cfc003fc
noncomputable def c4295tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0fffcffff00ffc0ff0c3fcf3ce3ff3830ce0fff4f0323c338c03f
noncomputable def c4295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c4295tl c4295tr
noncomputable def c4295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4295t⟩
theorem c4295tl_closed : every (GhostNGram.checkLocal c4295M c4295S 2) c4295tl.values = true := by
  decide +kernel
theorem c4295tr_closed : every (GhostNGram.checkLocal c4295M c4295S 2) c4295tr.values = true := by
  decide +kernel
theorem c4295t_closed : every (GhostNGram.checkLocal c4295M c4295S 2) c4295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c4295tl c4295tr (by decide +kernel) c4295tl_closed c4295tr_closed
noncomputable def c4295 : VerifiedNonhalting4 := ⟨c4295M,
  GhostNGram.check_neverHalts c4295M c4295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4295t_closed)⟩
noncomputable def c4296M : Machine 4 := unpackMachine4 20502244677
noncomputable def c4296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1f0c83fc3ff00f10cf0f3c00c03f030f0cfc
noncomputable def c4296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcfceff38cfff038ccef3c8ff2ffcbcce
noncomputable def c4296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4296tl c4296tr
noncomputable def c4296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4296t⟩
theorem c4296tl_closed : every (GhostNGram.checkLocal c4296M c4296S 1) c4296tl.values = true := by
  decide +kernel
theorem c4296tr_closed : every (GhostNGram.checkLocal c4296M c4296S 1) c4296tr.values = true := by
  decide +kernel
theorem c4296t_closed : every (GhostNGram.checkLocal c4296M c4296S 1) c4296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4296tl c4296tr (by decide +kernel) c4296tl_closed c4296tr_closed
noncomputable def c4296 : VerifiedNonhalting4 := ⟨c4296M,
  GhostNGram.check_neverHalts c4296M c4296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4296t_closed)⟩
noncomputable def c4297M : Machine 4 := unpackMachine4 20572644677
noncomputable def c4297tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0c3c00c03f000f033c
noncomputable def c4297tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8f32fcc8c3203c43f100cbc32
noncomputable def c4297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c4297tll c4297tlr
noncomputable def c4297trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3830e3c38c0e3fcbff2003bc0e
noncomputable def c4297trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc0c3f338fceff380ff
noncomputable def c4297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c4297trl c4297trr
noncomputable def c4297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4297tl c4297tr
noncomputable def c4297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4297t⟩
theorem c4297tll_closed : every (GhostNGram.checkLocal c4297M c4297S 1) c4297tll.values = true := by
  decide +kernel
theorem c4297tlr_closed : every (GhostNGram.checkLocal c4297M c4297S 1) c4297tlr.values = true := by
  decide +kernel
theorem c4297tl_closed : every (GhostNGram.checkLocal c4297M c4297S 1) c4297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c4297tll c4297tlr (by decide +kernel) c4297tll_closed c4297tlr_closed
theorem c4297trl_closed : every (GhostNGram.checkLocal c4297M c4297S 1) c4297trl.values = true := by
  decide +kernel
theorem c4297trr_closed : every (GhostNGram.checkLocal c4297M c4297S 1) c4297trr.values = true := by
  decide +kernel
theorem c4297tr_closed : every (GhostNGram.checkLocal c4297M c4297S 1) c4297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c4297trl c4297trr (by decide +kernel) c4297trl_closed c4297trr_closed
theorem c4297t_closed : every (GhostNGram.checkLocal c4297M c4297S 1) c4297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4297tl c4297tr (by decide +kernel) c4297tl_closed c4297tr_closed
noncomputable def c4297 : VerifiedNonhalting4 := ⟨c4297M,
  GhostNGram.check_neverHalts c4297M c4297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4297t_closed)⟩
noncomputable def c4298M : Machine 4 := unpackMachine4 20700644677
noncomputable def c4298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc8032f0c83fc00c0c3c3cf00f1
noncomputable def c4298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0c333fccceffc800e0c38fce
noncomputable def c4298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4298tl c4298tr
noncomputable def c4298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4298t⟩
theorem c4298tl_closed : every (GhostNGram.checkLocal c4298M c4298S 1) c4298tl.values = true := by
  decide +kernel
theorem c4298tr_closed : every (GhostNGram.checkLocal c4298M c4298S 1) c4298tr.values = true := by
  decide +kernel
theorem c4298t_closed : every (GhostNGram.checkLocal c4298M c4298S 1) c4298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4298tl c4298tr (by decide +kernel) c4298tl_closed c4298tr_closed
noncomputable def c4298 : VerifiedNonhalting4 := ⟨c4298M,
  GhostNGram.check_neverHalts c4298M c4298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4298t_closed)⟩
noncomputable def c4299M : Machine 4 := unpackMachine4 20764644677
noncomputable def c4299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cbff2f0c83f100cbf323ff0cfc0ff0c3c00c00f03cf00f1
noncomputable def c4299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff00fffce030c33ff33bf0e333830e303bc0e3c38fce
noncomputable def c4299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c4299tl c4299tr
noncomputable def c4299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4299t⟩
theorem c4299tl_closed : every (GhostNGram.checkLocal c4299M c4299S 1) c4299tl.values = true := by
  decide +kernel
theorem c4299tr_closed : every (GhostNGram.checkLocal c4299M c4299S 1) c4299tr.values = true := by
  decide +kernel
theorem c4299t_closed : every (GhostNGram.checkLocal c4299M c4299S 1) c4299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c4299tl c4299tr (by decide +kernel) c4299tl_closed c4299tr_closed
noncomputable def c4299 : VerifiedNonhalting4 := ⟨c4299M,
  GhostNGram.check_neverHalts c4299M c4299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4299t_closed)⟩
noncomputable def c4300M : Machine 4 := unpackMachine4 20892644677
noncomputable def c4300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80f100c8f3c00c033030f03fc
noncomputable def c4300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0c333fcccef3cbff20c38fce
noncomputable def c4300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c4300tl c4300tr
noncomputable def c4300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4300t⟩
theorem c4300tl_closed : every (GhostNGram.checkLocal c4300M c4300S 1) c4300tl.values = true := by
  decide +kernel
theorem c4300tr_closed : every (GhostNGram.checkLocal c4300M c4300S 1) c4300tr.values = true := by
  decide +kernel
theorem c4300t_closed : every (GhostNGram.checkLocal c4300M c4300S 1) c4300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c4300tl c4300tr (by decide +kernel) c4300tl_closed c4300tr_closed
noncomputable def c4300 : VerifiedNonhalting4 := ⟨c4300M,
  GhostNGram.check_neverHalts c4300M c4300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4300t_closed)⟩
noncomputable def c4301M : Machine 4 := unpackMachine4 21020644677
noncomputable def c4301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8032f0c83fc00c0c3c3cf00f1
noncomputable def c4301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0c333fcccef3cbff20c38fce
noncomputable def c4301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c4301tl c4301tr
noncomputable def c4301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4301t⟩
theorem c4301tl_closed : every (GhostNGram.checkLocal c4301M c4301S 1) c4301tl.values = true := by
  decide +kernel
theorem c4301tr_closed : every (GhostNGram.checkLocal c4301M c4301S 1) c4301tr.values = true := by
  decide +kernel
theorem c4301t_closed : every (GhostNGram.checkLocal c4301M c4301S 1) c4301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c4301tl c4301tr (by decide +kernel) c4301tl_closed c4301tr_closed
noncomputable def c4301 : VerifiedNonhalting4 := ⟨c4301M,
  GhostNGram.check_neverHalts c4301M c4301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4301t_closed)⟩
noncomputable def c4302M : Machine 4 := unpackMachine4 21084644677
noncomputable def c4302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf200cbc32fcc83fc00c0c3c3cf00f1
noncomputable def c4302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0c333fc0030c38cce3f38303
noncomputable def c4302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4302tl c4302tr
noncomputable def c4302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4302t⟩
theorem c4302tl_closed : every (GhostNGram.checkLocal c4302M c4302S 1) c4302tl.values = true := by
  decide +kernel
theorem c4302tr_closed : every (GhostNGram.checkLocal c4302M c4302S 1) c4302tr.values = true := by
  decide +kernel
theorem c4302t_closed : every (GhostNGram.checkLocal c4302M c4302S 1) c4302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4302tl c4302tr (by decide +kernel) c4302tl_closed c4302tr_closed
noncomputable def c4302 : VerifiedNonhalting4 := ⟨c4302M,
  GhostNGram.check_neverHalts c4302M c4302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4302t_closed)⟩
noncomputable def c4303M : Machine 4 := unpackMachine4 21212644677
noncomputable def c4303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0f333fccceffc830e3f3bf3200cbc320ff003030f0f3c03c7cf2
noncomputable def c4303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4303t⟩
theorem c4303t_closed : every (GhostNGram.checkLocal c4303M c4303S 1) c4303t.values = true := by
  decide +kernel
noncomputable def c4303 : VerifiedNonhalting4 := ⟨c4303M,
  GhostNGram.check_neverHalts c4303M c4303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4303t_closed)⟩
noncomputable def c4304M : Machine 4 := unpackMachine4 21340644677
noncomputable def c4304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf200cbc32fcc83fc00c0c3c3cf00f1
noncomputable def c4304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3f380f333fcf0e0038c0e0c38cce
noncomputable def c4304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4304tl c4304tr
noncomputable def c4304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4304t⟩
theorem c4304tl_closed : every (GhostNGram.checkLocal c4304M c4304S 1) c4304tl.values = true := by
  decide +kernel
theorem c4304tr_closed : every (GhostNGram.checkLocal c4304M c4304S 1) c4304tr.values = true := by
  decide +kernel
theorem c4304t_closed : every (GhostNGram.checkLocal c4304M c4304S 1) c4304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4304tl c4304tr (by decide +kernel) c4304tl_closed c4304tr_closed
noncomputable def c4304 : VerifiedNonhalting4 := ⟨c4304M,
  GhostNGram.check_neverHalts c4304M c4304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4304t_closed)⟩
noncomputable def c4305M : Machine 4 := unpackMachine4 21404644677
noncomputable def c4305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf2ffc8032f0cbf3203f03fc00c0c3c3cf00f1
noncomputable def c4305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff3338fce303830e3c380f3
noncomputable def c4305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c4305tl c4305tr
noncomputable def c4305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4305t⟩
theorem c4305tl_closed : every (GhostNGram.checkLocal c4305M c4305S 1) c4305tl.values = true := by
  decide +kernel
theorem c4305tr_closed : every (GhostNGram.checkLocal c4305M c4305S 1) c4305tr.values = true := by
  decide +kernel
theorem c4305t_closed : every (GhostNGram.checkLocal c4305M c4305S 1) c4305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c4305tl c4305tr (by decide +kernel) c4305tl_closed c4305tr_closed
noncomputable def c4305 : VerifiedNonhalting4 := ⟨c4305M,
  GhostNGram.check_neverHalts c4305M c4305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4305t_closed)⟩
noncomputable def c4306M : Machine 4 := unpackMachine4 21532644677
noncomputable def c4306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f32f3c803203c43f1f0c8cfc0ff0c3c00c03f03cf0ffc
noncomputable def c4306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffffcef338fce03ccf0efc3bc0e0038c0e0c38cce
noncomputable def c4306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4306tl c4306tr
noncomputable def c4306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4306t⟩
theorem c4306tl_closed : every (GhostNGram.checkLocal c4306M c4306S 1) c4306tl.values = true := by
  decide +kernel
theorem c4306tr_closed : every (GhostNGram.checkLocal c4306M c4306S 1) c4306tr.values = true := by
  decide +kernel
theorem c4306t_closed : every (GhostNGram.checkLocal c4306M c4306S 1) c4306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4306tl c4306tr (by decide +kernel) c4306tl_closed c4306tr_closed
noncomputable def c4306 : VerifiedNonhalting4 := ⟨c4306M,
  GhostNGram.check_neverHalts c4306M c4306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4306t_closed)⟩
noncomputable def c4307M : Machine 4 := unpackMachine4 21596644677
noncomputable def c4307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2ffcbc320fc4032fcc83fc3ff0f3c00c0c3c33f00f1
noncomputable def c4307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff3f3bfce03cff0e333830e303bc0e3c3bcce
noncomputable def c4307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c4307tl c4307tr
noncomputable def c4307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4307t⟩
theorem c4307tl_closed : every (GhostNGram.checkLocal c4307M c4307S 1) c4307tl.values = true := by
  decide +kernel
theorem c4307tr_closed : every (GhostNGram.checkLocal c4307M c4307S 1) c4307tr.values = true := by
  decide +kernel
theorem c4307t_closed : every (GhostNGram.checkLocal c4307M c4307S 1) c4307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c4307tl c4307tr (by decide +kernel) c4307tl_closed c4307tr_closed
noncomputable def c4307 : VerifiedNonhalting4 := ⟨c4307M,
  GhostNGram.check_neverHalts c4307M c4307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4307t_closed)⟩
noncomputable def c4308M : Machine 4 := unpackMachine4 21660644677
noncomputable def c4308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf200cbc32fcc83fc00c0c3c3cf00f1
noncomputable def c4308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3f333fcfceffc830e33380f3
noncomputable def c4308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4308tl c4308tr
noncomputable def c4308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4308t⟩
theorem c4308tl_closed : every (GhostNGram.checkLocal c4308M c4308S 1) c4308tl.values = true := by
  decide +kernel
theorem c4308tr_closed : every (GhostNGram.checkLocal c4308M c4308S 1) c4308tr.values = true := by
  decide +kernel
theorem c4308t_closed : every (GhostNGram.checkLocal c4308M c4308S 1) c4308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4308tl c4308tr (by decide +kernel) c4308tl_closed c4308tr_closed
noncomputable def c4308 : VerifiedNonhalting4 := ⟨c4308M,
  GhostNGram.check_neverHalts c4308M c4308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4308t_closed)⟩
noncomputable def c4309M : Machine 4 := unpackMachine4 21724644677
noncomputable def c4309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc8032f0c83fc00c0c3c3cf00f1
noncomputable def c4309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3f333fcfceffc830e33380f3
noncomputable def c4309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4309tl c4309tr
noncomputable def c4309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4309t⟩
theorem c4309tl_closed : every (GhostNGram.checkLocal c4309M c4309S 1) c4309tl.values = true := by
  decide +kernel
theorem c4309tr_closed : every (GhostNGram.checkLocal c4309M c4309S 1) c4309tr.values = true := by
  decide +kernel
theorem c4309t_closed : every (GhostNGram.checkLocal c4309M c4309S 1) c4309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4309tl c4309tr (by decide +kernel) c4309tl_closed c4309tr_closed
noncomputable def c4309 : VerifiedNonhalting4 := ⟨c4309M,
  GhostNGram.check_neverHalts c4309M c4309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4309t_closed)⟩
noncomputable def c4310M : Machine 4 := unpackMachine4 20511844677
noncomputable def c4310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cbff2f0c80f10fc7f320ff00fc33f0c3c00c00f03cf0ffc
noncomputable def c4310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc33f00fcc3f3cffcce3f3bf0ef038f0e333bfce
noncomputable def c4310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4310tl c4310tr
noncomputable def c4310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4310t⟩
theorem c4310tl_closed : every (GhostNGram.checkLocal c4310M c4310S 1) c4310tl.values = true := by
  decide +kernel
theorem c4310tr_closed : every (GhostNGram.checkLocal c4310M c4310S 1) c4310tr.values = true := by
  decide +kernel
theorem c4310t_closed : every (GhostNGram.checkLocal c4310M c4310S 1) c4310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4310tl c4310tr (by decide +kernel) c4310tl_closed c4310tr_closed
noncomputable def c4310 : VerifiedNonhalting4 := ⟨c4310M,
  GhostNGram.check_neverHalts c4310M c4310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4310t_closed)⟩
noncomputable def c4311M : Machine 4 := unpackMachine4 20518244677
noncomputable def c4311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0c8cfef3f8ffcfff3c3c00c0c3c0ff00f1
noncomputable def c4311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4311t⟩
theorem c4311t_closed : every (GhostNGram.checkLocal c4311M c4311S 1) c4311t.values = true := by
  decide +kernel
noncomputable def c4311 : VerifiedNonhalting4 := ⟨c4311M,
  GhostNGram.check_neverHalts c4311M c4311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4311t_closed)⟩
noncomputable def c4312M : Machine 4 := unpackMachine4 20521508677
noncomputable def c4312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c7c0df0c40f133c43fc3ff0c3c00c3c30f0f3ffc
noncomputable def c4312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fff3e33fbcfef0f833ef337c3230f8f3e
noncomputable def c4312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4312tl c4312tr
noncomputable def c4312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4312t⟩
theorem c4312tl_closed : every (GhostNGram.checkLocal c4312M c4312S 1) c4312tl.values = true := by
  decide +kernel
theorem c4312tr_closed : every (GhostNGram.checkLocal c4312M c4312S 1) c4312tr.values = true := by
  decide +kernel
theorem c4312t_closed : every (GhostNGram.checkLocal c4312M c4312S 1) c4312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4312tl c4312tr (by decide +kernel) c4312tl_closed c4312tr_closed
noncomputable def c4312 : VerifiedNonhalting4 := ⟨c4312M,
  GhostNGram.check_neverHalts c4312M c4312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4312t_closed)⟩
noncomputable def c4313M : Machine 4 := unpackMachine4 20521516677
noncomputable def c4313tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0cfcf0f0f3cfcf3cf0ffc3f3000c3c3003c0c3c
noncomputable def c4313tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0dfc37cf10fc7ff1f0c7f310ff0ffcfff00f1
noncomputable def c4313tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c4313tll c4313tlr
noncomputable def c4313trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf8cfe30fbc3e3cfbf32f3cbfcdf334fcdf0cbff2
noncomputable def c4313trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcfff0fc33f3ffbffe30fcf3f
noncomputable def c4313tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c4313trl c4313trr
noncomputable def c4313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4313tl c4313tr
noncomputable def c4313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4313t⟩
theorem c4313tll_closed : every (GhostNGram.checkLocal c4313M c4313S 1) c4313tll.values = true := by
  decide +kernel
theorem c4313tlr_closed : every (GhostNGram.checkLocal c4313M c4313S 1) c4313tlr.values = true := by
  decide +kernel
theorem c4313tl_closed : every (GhostNGram.checkLocal c4313M c4313S 1) c4313tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c4313tll c4313tlr (by decide +kernel) c4313tll_closed c4313tlr_closed
theorem c4313trl_closed : every (GhostNGram.checkLocal c4313M c4313S 1) c4313trl.values = true := by
  decide +kernel
theorem c4313trr_closed : every (GhostNGram.checkLocal c4313M c4313S 1) c4313trr.values = true := by
  decide +kernel
theorem c4313tr_closed : every (GhostNGram.checkLocal c4313M c4313S 1) c4313tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c4313trl c4313trr (by decide +kernel) c4313trl_closed c4313trr_closed
theorem c4313t_closed : every (GhostNGram.checkLocal c4313M c4313S 1) c4313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4313tl c4313tr (by decide +kernel) c4313tl_closed c4313tr_closed
noncomputable def c4313 : VerifiedNonhalting4 := ⟨c4313M,
  GhostNGram.check_neverHalts c4313M c4313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4313t_closed)⟩
noncomputable def c4314M : Machine 4 := unpackMachine4 20521588677
noncomputable def c4314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc3233f80f100c0c3c0ff3c3d
noncomputable def c4314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4314t⟩
theorem c4314t_closed : every (GhostNGram.checkLocal c4314M c4314S 1) c4314t.values = true := by
  decide +kernel
noncomputable def c4314 : VerifiedNonhalting4 := ⟨c4314M,
  GhostNGram.check_neverHalts c4314M c4314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4314t_closed)⟩
noncomputable def c4315M : Machine 4 := unpackMachine4 20521596677
noncomputable def c4315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc3233f80f100c0c3c0ff3c3d
noncomputable def c4315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4315t⟩
theorem c4315t_closed : every (GhostNGram.checkLocal c4315M c4315S 1) c4315t.values = true := by
  decide +kernel
noncomputable def c4315 : VerifiedNonhalting4 := ⟨c4315M,
  GhostNGram.check_neverHalts c4315M c4315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4315t_closed)⟩
noncomputable def c4316M : Machine 4 := unpackMachine4 20524644677
noncomputable def c4316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0f8cfef3fbffc03c43fc00c0c3c3ff3c32
noncomputable def c4316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4316t⟩
theorem c4316t_closed : every (GhostNGram.checkLocal c4316M c4316S 1) c4316t.values = true := by
  decide +kernel
noncomputable def c4316 : VerifiedNonhalting4 := ⟨c4316M,
  GhostNGram.check_neverHalts c4316M c4316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4316t_closed)⟩
noncomputable def c4317M : Machine 4 := unpackMachine4 20591844677
noncomputable def c4317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffcf0f0cfc00c303030f3cfc
noncomputable def c4317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff00fc3f33fccfef3c7c32f0fbcfe
noncomputable def c4317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c4317tl c4317tr
noncomputable def c4317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4317t⟩
theorem c4317tl_closed : every (GhostNGram.checkLocal c4317M c4317S 1) c4317tl.values = true := by
  decide +kernel
theorem c4317tr_closed : every (GhostNGram.checkLocal c4317M c4317S 1) c4317tr.values = true := by
  decide +kernel
theorem c4317t_closed : every (GhostNGram.checkLocal c4317M c4317S 1) c4317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c4317tl c4317tr (by decide +kernel) c4317tl_closed c4317tr_closed
noncomputable def c4317 : VerifiedNonhalting4 := ⟨c4317M,
  GhostNGram.check_neverHalts c4317M c4317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4317t_closed)⟩
noncomputable def c4318M : Machine 4 := unpackMachine4 20719844677
noncomputable def c4318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f1c0c8ffcfff00f1f3f03fc00c0c3c33f33fc
noncomputable def c4318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccc3f30fc3ff3f8c03c0fbc3e33fbc03
noncomputable def c4318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4318tl c4318tr
noncomputable def c4318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4318t⟩
theorem c4318tl_closed : every (GhostNGram.checkLocal c4318M c4318S 1) c4318tl.values = true := by
  decide +kernel
theorem c4318tr_closed : every (GhostNGram.checkLocal c4318M c4318S 1) c4318tr.values = true := by
  decide +kernel
theorem c4318t_closed : every (GhostNGram.checkLocal c4318M c4318S 1) c4318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4318tl c4318tr (by decide +kernel) c4318tl_closed c4318tr_closed
noncomputable def c4318 : VerifiedNonhalting4 := ⟨c4318M,
  GhostNGram.check_neverHalts c4318M c4318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4318t_closed)⟩
noncomputable def c4319M : Machine 4 := unpackMachine4 20783844677
noncomputable def c4319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4ffcfff00f1f3f03fc00c0c3c33f33fc
noncomputable def c4319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff00fc3f33fc003f0f8cfef3fb003
noncomputable def c4319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4319tl c4319tr
noncomputable def c4319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4319t⟩
theorem c4319tl_closed : every (GhostNGram.checkLocal c4319M c4319S 1) c4319tl.values = true := by
  decide +kernel
theorem c4319tr_closed : every (GhostNGram.checkLocal c4319M c4319S 1) c4319tr.values = true := by
  decide +kernel
theorem c4319t_closed : every (GhostNGram.checkLocal c4319M c4319S 1) c4319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4319tl c4319tr (by decide +kernel) c4319tl_closed c4319tr_closed
noncomputable def c4319 : VerifiedNonhalting4 := ⟨c4319M,
  GhostNGram.check_neverHalts c4319M c4319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4319t_closed)⟩
noncomputable def c4320M : Machine 4 := unpackMachine4 20911844677
noncomputable def c4320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c0c3cf0f3cfc
noncomputable def c4320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffcfef0cbc3e33fbc03
noncomputable def c4320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4320tl c4320tr
noncomputable def c4320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4320t⟩
theorem c4320tl_closed : every (GhostNGram.checkLocal c4320M c4320S 1) c4320tl.values = true := by
  decide +kernel
theorem c4320tr_closed : every (GhostNGram.checkLocal c4320M c4320S 1) c4320tr.values = true := by
  decide +kernel
theorem c4320t_closed : every (GhostNGram.checkLocal c4320M c4320S 1) c4320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4320tl c4320tr (by decide +kernel) c4320tl_closed c4320tr_closed
noncomputable def c4320 : VerifiedNonhalting4 := ⟨c4320M,
  GhostNGram.check_neverHalts c4320M c4320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4320t_closed)⟩
noncomputable def c4321M : Machine 4 := unpackMachine4 21039844677
noncomputable def c4321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff3cfc00c0c3c33f03fc
noncomputable def c4321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffcfe30fbc3e33fbc03
noncomputable def c4321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4321tl c4321tr
noncomputable def c4321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4321t⟩
theorem c4321tl_closed : every (GhostNGram.checkLocal c4321M c4321S 1) c4321tl.values = true := by
  decide +kernel
theorem c4321tr_closed : every (GhostNGram.checkLocal c4321M c4321S 1) c4321tr.values = true := by
  decide +kernel
theorem c4321t_closed : every (GhostNGram.checkLocal c4321M c4321S 1) c4321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4321tl c4321tr (by decide +kernel) c4321tl_closed c4321tr_closed
noncomputable def c4321 : VerifiedNonhalting4 := ⟨c4321M,
  GhostNGram.check_neverHalts c4321M c4321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4321t_closed)⟩
noncomputable def c4322M : Machine 4 := unpackMachine4 21103844677
noncomputable def c4322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c0c3c03f3cfc
noncomputable def c4322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffcfe30fbc3e33fbc03
noncomputable def c4322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4322tl c4322tr
noncomputable def c4322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4322t⟩
theorem c4322tl_closed : every (GhostNGram.checkLocal c4322M c4322S 1) c4322tl.values = true := by
  decide +kernel
theorem c4322tr_closed : every (GhostNGram.checkLocal c4322M c4322S 1) c4322tr.values = true := by
  decide +kernel
theorem c4322t_closed : every (GhostNGram.checkLocal c4322M c4322S 1) c4322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4322tl c4322tr (by decide +kernel) c4322tl_closed c4322tr_closed
noncomputable def c4322 : VerifiedNonhalting4 := ⟨c4322M,
  GhostNGram.check_neverHalts c4322M c4322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4322t_closed)⟩
noncomputable def c4323M : Machine 4 := unpackMachine4 21359844677
noncomputable def c4323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffcfef0f8cfef0cc0f13ff3ffcf3f003030f0cfc0ff3c32
noncomputable def c4323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4323t⟩
theorem c4323t_closed : every (GhostNGram.checkLocal c4323M c4323S 1) c4323t.values = true := by
  decide +kernel
noncomputable def c4323 : VerifiedNonhalting4 := ⟨c4323M,
  GhostNGram.check_neverHalts c4323M c4323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4323t_closed)⟩
noncomputable def c4324M : Machine 4 := unpackMachine4 21423844677
noncomputable def c4324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffcfef0f8cfef0cc0f13ff3ffcf3f003030f0cfc0ff3c32
noncomputable def c4324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4324t⟩
theorem c4324t_closed : every (GhostNGram.checkLocal c4324M c4324S 1) c4324t.values = true := by
  decide +kernel
noncomputable def c4324 : VerifiedNonhalting4 := ⟨c4324M,
  GhostNGram.check_neverHalts c4324M c4324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4324t_closed)⟩
noncomputable def c4325M : Machine 4 := unpackMachine4 21551844677
noncomputable def c4325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffcfef0f8cfef0cc0f13ff3ffcf3f003030f0cfc0ff3c32
noncomputable def c4325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4325t⟩
theorem c4325t_closed : every (GhostNGram.checkLocal c4325M c4325S 1) c4325t.values = true := by
  decide +kernel
noncomputable def c4325 : VerifiedNonhalting4 := ⟨c4325M,
  GhostNGram.check_neverHalts c4325M c4325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4325t_closed)⟩
noncomputable def c4326M : Machine 4 := unpackMachine4 21679844677
noncomputable def c4326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffcfef0f8cfef0cc0f13ff3ffcf3f003030f0cfc0ff3c32
noncomputable def c4326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4326t⟩
theorem c4326t_closed : every (GhostNGram.checkLocal c4326M c4326S 1) c4326t.values = true := by
  decide +kernel
noncomputable def c4326 : VerifiedNonhalting4 := ⟨c4326M,
  GhostNGram.check_neverHalts c4326M c4326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4326t_closed)⟩
noncomputable def c4327M : Machine 4 := unpackMachine4 21743844677
noncomputable def c4327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffcfef0f8cfef0cc0f13ff3ffcf3f003030f0cfc0ff3c32
noncomputable def c4327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4327t⟩
theorem c4327t_closed : every (GhostNGram.checkLocal c4327M c4327S 1) c4327t.values = true := by
  decide +kernel
noncomputable def c4327 : VerifiedNonhalting4 := ⟨c4327M,
  GhostNGram.check_neverHalts c4327M c4327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4327t_closed)⟩
noncomputable def c4328M : Machine 4 := unpackMachine4 20534244677
noncomputable def c4328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfff0c8cfe0ff003030f00f1
noncomputable def c4328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4328t⟩
theorem c4328t_closed : every (GhostNGram.checkLocal c4328M c4328S 1) c4328t.values = true := by
  decide +kernel
noncomputable def c4328 : VerifiedNonhalting4 := ⟨c4328M,
  GhostNGram.check_neverHalts c4328M c4328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4328t_closed)⟩
noncomputable def c4329M : Machine 4 := unpackMachine4 20604644677
noncomputable def c4329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0ccff0ff80fe33f8ffe0fc80f1f0c80fc00c0c3c0ff0c3e
noncomputable def c4329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4329t⟩
theorem c4329t_closed : every (GhostNGram.checkLocal c4329M c4329S 1) c4329t.values = true := by
  decide +kernel
noncomputable def c4329 : VerifiedNonhalting4 := ⟨c4329M,
  GhostNGram.check_neverHalts c4329M c4329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4329t_closed)⟩
noncomputable def c4330M : Machine 4 := unpackMachine4 20732644677
noncomputable def c4330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0ccff33f83fe3ffbc320fc83fc00c0c3c03c40fe
noncomputable def c4330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4330t⟩
theorem c4330t_closed : every (GhostNGram.checkLocal c4330M c4330S 1) c4330t.values = true := by
  decide +kernel
noncomputable def c4330 : VerifiedNonhalting4 := ⟨c4330M,
  GhostNGram.check_neverHalts c4330M c4330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4330t_closed)⟩
noncomputable def c4331M : Machine 4 := unpackMachine4 20796644677
noncomputable def c4331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80f10fc7c3233f03fc00c03f030f0ffc
noncomputable def c4331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f0c0ff33fcffe33fbcfe0ffbffe
noncomputable def c4331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4331tl c4331tr
noncomputable def c4331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4331t⟩
theorem c4331tl_closed : every (GhostNGram.checkLocal c4331M c4331S 1) c4331tl.values = true := by
  decide +kernel
theorem c4331tr_closed : every (GhostNGram.checkLocal c4331M c4331S 1) c4331tr.values = true := by
  decide +kernel
theorem c4331t_closed : every (GhostNGram.checkLocal c4331M c4331S 1) c4331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4331tl c4331tr (by decide +kernel) c4331tl_closed c4331tr_closed
noncomputable def c4331 : VerifiedNonhalting4 := ⟨c4331M,
  GhostNGram.check_neverHalts c4331M c4331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4331t_closed)⟩
noncomputable def c4332M : Machine 4 := unpackMachine4 20924644677
noncomputable def c4332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc80f1f0c8f3c00c033030f03fc
noncomputable def c4332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3c333fc3fe0fcbff233f8ffe
noncomputable def c4332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4332tl c4332tr
noncomputable def c4332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4332t⟩
theorem c4332tl_closed : every (GhostNGram.checkLocal c4332M c4332S 1) c4332tl.values = true := by
  decide +kernel
theorem c4332tr_closed : every (GhostNGram.checkLocal c4332M c4332S 1) c4332tr.values = true := by
  decide +kernel
theorem c4332t_closed : every (GhostNGram.checkLocal c4332M c4332S 1) c4332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4332tl c4332tr (by decide +kernel) c4332tl_closed c4332tr_closed
noncomputable def c4332 : VerifiedNonhalting4 := ⟨c4332M,
  GhostNGram.check_neverHalts c4332M c4332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4332t_closed)⟩
noncomputable def c4333M : Machine 4 := unpackMachine4 21052644677
noncomputable def c4333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2f0c8332fcc83fc00c0c3c3cf00f1
noncomputable def c4333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3c333fcffeffc8cfe0ff80c3
noncomputable def c4333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4333tl c4333tr
noncomputable def c4333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4333t⟩
theorem c4333tl_closed : every (GhostNGram.checkLocal c4333M c4333S 1) c4333tl.values = true := by
  decide +kernel
theorem c4333tr_closed : every (GhostNGram.checkLocal c4333M c4333S 1) c4333tr.values = true := by
  decide +kernel
theorem c4333t_closed : every (GhostNGram.checkLocal c4333M c4333S 1) c4333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4333tl c4333tr (by decide +kernel) c4333tl_closed c4333tr_closed
noncomputable def c4333 : VerifiedNonhalting4 := ⟨c4333M,
  GhostNGram.check_neverHalts c4333M c4333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4333t_closed)⟩
noncomputable def c4334M : Machine 4 := unpackMachine4 21116644677
noncomputable def c4334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f0cbf32f3c83fc00c0c3c3cf00f1
noncomputable def c4334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3c333fc00333f83fe3ff8303
noncomputable def c4334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4334tl c4334tr
noncomputable def c4334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4334t⟩
theorem c4334tl_closed : every (GhostNGram.checkLocal c4334M c4334S 1) c4334tl.values = true := by
  decide +kernel
theorem c4334tr_closed : every (GhostNGram.checkLocal c4334M c4334S 1) c4334tr.values = true := by
  decide +kernel
theorem c4334t_closed : every (GhostNGram.checkLocal c4334M c4334S 1) c4334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4334tl c4334tr (by decide +kernel) c4334tl_closed c4334tr_closed
noncomputable def c4334 : VerifiedNonhalting4 := ⟨c4334M,
  GhostNGram.check_neverHalts c4334M c4334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4334t_closed)⟩
noncomputable def c4335M : Machine 4 := unpackMachine4 21244644677
noncomputable def c4335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffffe0fcc3fe33fbcfe3ff83f203c7c320ff003030f0cfc3ff3c3e
noncomputable def c4335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4335t⟩
theorem c4335t_closed : every (GhostNGram.checkLocal c4335M c4335S 1) c4335t.values = true := by
  decide +kernel
noncomputable def c4335 : VerifiedNonhalting4 := ⟨c4335M,
  GhostNGram.check_neverHalts c4335M c4335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4335t_closed)⟩
noncomputable def c4336M : Machine 4 := unpackMachine4 21372644677
noncomputable def c4336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f333fccfe0ff8ffe03c7c3200c0c3c0ff03f2
noncomputable def c4336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4336t⟩
theorem c4336t_closed : every (GhostNGram.checkLocal c4336M c4336S 1) c4336t.values = true := by
  decide +kernel
noncomputable def c4336 : VerifiedNonhalting4 := ⟨c4336M,
  GhostNGram.check_neverHalts c4336M c4336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4336t_closed)⟩
noncomputable def c4337M : Machine 4 := unpackMachine4 21436644677
noncomputable def c4337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ff8ffe0fcfc320fc83fc00c0c3c03c4cfe
noncomputable def c4337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4337t⟩
theorem c4337t_closed : every (GhostNGram.checkLocal c4337M c4337S 1) c4337t.values = true := by
  decide +kernel
noncomputable def c4337 : VerifiedNonhalting4 := ⟨c4337M,
  GhostNGram.check_neverHalts c4337M c4337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4337t_closed)⟩
noncomputable def c4338M : Machine 4 := unpackMachine4 21564644677
noncomputable def c4338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323ff00f10fc4cfc00c03f030f03fc
noncomputable def c4338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffffe0fcc3fef0f8cfef3f8ffe
noncomputable def c4338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4338tl c4338tr
noncomputable def c4338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4338t⟩
theorem c4338tl_closed : every (GhostNGram.checkLocal c4338M c4338S 1) c4338tl.values = true := by
  decide +kernel
theorem c4338tr_closed : every (GhostNGram.checkLocal c4338M c4338S 1) c4338tr.values = true := by
  decide +kernel
theorem c4338t_closed : every (GhostNGram.checkLocal c4338M c4338S 1) c4338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4338tl c4338tr (by decide +kernel) c4338tl_closed c4338tr_closed
noncomputable def c4338 : VerifiedNonhalting4 := ⟨c4338M,
  GhostNGram.check_neverHalts c4338M c4338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4338t_closed)⟩
noncomputable def c4339M : Machine 4 := unpackMachine4 21628644677
noncomputable def c4339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80f10fc43fc00c0c3c33f0ffc
noncomputable def c4339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffffe0fcc3fef0f8cfef3f8ffe
noncomputable def c4339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4339tl c4339tr
noncomputable def c4339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4339t⟩
theorem c4339tl_closed : every (GhostNGram.checkLocal c4339M c4339S 1) c4339tl.values = true := by
  decide +kernel
theorem c4339tr_closed : every (GhostNGram.checkLocal c4339M c4339S 1) c4339tr.values = true := by
  decide +kernel
theorem c4339t_closed : every (GhostNGram.checkLocal c4339M c4339S 1) c4339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4339tl c4339tr (by decide +kernel) c4339tl_closed c4339tr_closed
noncomputable def c4339 : VerifiedNonhalting4 := ⟨c4339M,
  GhostNGram.check_neverHalts c4339M c4339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4339t_closed)⟩
noncomputable def c4340M : Machine 4 := unpackMachine4 21692644677
noncomputable def c4340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f333fccfe0ff8ffe03c7c3200c0c3c0ff03f2
noncomputable def c4340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4340t⟩
theorem c4340t_closed : every (GhostNGram.checkLocal c4340M c4340S 1) c4340t.values = true := by
  decide +kernel
noncomputable def c4340 : VerifiedNonhalting4 := ⟨c4340M,
  GhostNGram.check_neverHalts c4340M c4340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4340t_closed)⟩
noncomputable def c4341M : Machine 4 := unpackMachine4 21756644677
noncomputable def c4341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f333fccfe0ff8ffe03c7c3200c0c3c0ff03f2
noncomputable def c4341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4341t⟩
theorem c4341t_closed : every (GhostNGram.checkLocal c4341M c4341S 1) c4341t.values = true := by
  decide +kernel
noncomputable def c4341 : VerifiedNonhalting4 := ⟨c4341M,
  GhostNGram.check_neverHalts c4341M c4341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4341t_closed)⟩
noncomputable def c4342M : Machine 4 := unpackMachine4 20543844677
noncomputable def c4342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4ffc03c4cfc00c03f030f03fc
noncomputable def c4342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcffef0f8cfef3fbffe
noncomputable def c4342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4342tl c4342tr
noncomputable def c4342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4342t⟩
theorem c4342tl_closed : every (GhostNGram.checkLocal c4342M c4342S 1) c4342tl.values = true := by
  decide +kernel
theorem c4342tr_closed : every (GhostNGram.checkLocal c4342M c4342S 1) c4342tr.values = true := by
  decide +kernel
theorem c4342t_closed : every (GhostNGram.checkLocal c4342M c4342S 1) c4342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4342tl c4342tr (by decide +kernel) c4342tl_closed c4342tr_closed
noncomputable def c4342 : VerifiedNonhalting4 := ⟨c4342M,
  GhostNGram.check_neverHalts c4342M c4342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4342t_closed)⟩
noncomputable def c4343M : Machine 4 := unpackMachine4 21763060677
noncomputable def c4343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0cd0f37c3200c40f100c0c3030f000d
noncomputable def c4343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4343t⟩
theorem c4343t_closed : every (GhostNGram.checkLocal c4343M c4343S 1) c4343t.values = true := by
  decide +kernel
noncomputable def c4343 : VerifiedNonhalting4 := ⟨c4343M,
  GhostNGram.check_neverHalts c4343M c4343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4343t_closed)⟩
noncomputable def c4344M : Machine 4 := unpackMachine4 21775868677
noncomputable def c4344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0ce00fc3cd00c0c3c03c7c32
noncomputable def c4344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4344t⟩
theorem c4344t_closed : every (GhostNGram.checkLocal c4344M c4344S 1) c4344t.values = true := by
  decide +kernel
noncomputable def c4344 : VerifiedNonhalting4 := ⟨c4344M,
  GhostNGram.check_neverHalts c4344M c4344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4344t_closed)⟩
noncomputable def c4345M : Machine 4 := unpackMachine4 21785468677
noncomputable def c4345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0f37c32033833100c0cf030f00f1
noncomputable def c4345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4345t⟩
theorem c4345t_closed : every (GhostNGram.checkLocal c4345M c4345S 1) c4345t.values = true := by
  decide +kernel
noncomputable def c4345 : VerifiedNonhalting4 := ⟨c4345M,
  GhostNGram.check_neverHalts c4345M c4345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4345t_closed)⟩
noncomputable def c4346M : Machine 4 := unpackMachine4 21769476677
noncomputable def c4346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1c3c43f1cfc7cfcc0c4c3c00c0c3033f00f1
noncomputable def c4346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff00fc0ffc3fffcdf0cb3cdc3343cd3f37c0e
noncomputable def c4346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4346tl c4346tr
noncomputable def c4346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4346t⟩
theorem c4346tl_closed : every (GhostNGram.checkLocal c4346M c4346S 1) c4346tl.values = true := by
  decide +kernel
theorem c4346tr_closed : every (GhostNGram.checkLocal c4346M c4346S 1) c4346tr.values = true := by
  decide +kernel
theorem c4346t_closed : every (GhostNGram.checkLocal c4346M c4346S 1) c4346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4346tl c4346tr (by decide +kernel) c4346tl_closed c4346tr_closed
noncomputable def c4346 : VerifiedNonhalting4 := ⟨c4346M,
  GhostNGram.check_neverHalts c4346M c4346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4346t_closed)⟩
noncomputable def c4347M : Machine 4 := unpackMachine4 21801476677
noncomputable def c4347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4ff103c4cf1f3c4cfcf3f0c3c00c3c30f0f3c31
noncomputable def c4347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcffc0fc0ffc3fffcdf0c83cd3337ccd3f37c3e
noncomputable def c4347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4347tl c4347tr
noncomputable def c4347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4347t⟩
theorem c4347tl_closed : every (GhostNGram.checkLocal c4347M c4347S 1) c4347tl.values = true := by
  decide +kernel
theorem c4347tr_closed : every (GhostNGram.checkLocal c4347M c4347S 1) c4347tr.values = true := by
  decide +kernel
theorem c4347t_closed : every (GhostNGram.checkLocal c4347M c4347S 1) c4347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4347tl c4347tr (by decide +kernel) c4347tl_closed c4347tr_closed
noncomputable def c4347 : VerifiedNonhalting4 := ⟨c4347M,
  GhostNGram.check_neverHalts c4347M c4347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4347t_closed)⟩
noncomputable def c4348M : Machine 4 := unpackMachine4 21763092677
noncomputable def c4348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffccbcf2ffc80f10f34c3c00c03303cf3c32
noncomputable def c4348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4348t⟩
theorem c4348t_closed : every (GhostNGram.checkLocal c4348M c4348S 1) c4348t.values = true := by
  decide +kernel
noncomputable def c4348 : VerifiedNonhalting4 := ⟨c4348M,
  GhostNGram.check_neverHalts c4348M c4348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4348t_closed)⟩
noncomputable def c4349M : Machine 4 := unpackMachine4 21763100677
noncomputable def c4349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff03c43cdf0c8c3c00c0cf03fc0331
noncomputable def c4349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4349t⟩
theorem c4349t_closed : every (GhostNGram.checkLocal c4349M c4349S 1) c4349t.values = true := by
  decide +kernel
noncomputable def c4349 : VerifiedNonhalting4 := ⟨c4349M,
  GhostNGram.check_neverHalts c4349M c4349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4349t_closed)⟩
noncomputable def c4350M : Machine 4 := unpackMachine4 21891108677
noncomputable def c4350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0c333ffcf20ccbf32ffc80320c343cd03c403030f0f3c0037c32
noncomputable def c4350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4350t⟩
theorem c4350t_closed : every (GhostNGram.checkLocal c4350M c4350S 1) c4350t.values = true := by
  decide +kernel
noncomputable def c4350 : VerifiedNonhalting4 := ⟨c4350M,
  GhostNGram.check_neverHalts c4350M c4350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4350t_closed)⟩
noncomputable def c4351M : Machine 4 := unpackMachine4 22019108677
noncomputable def c4351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0cfccff030fcf2ffc803f0cc83cdf0c8f3c00c0c3c03c7f32
noncomputable def c4351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4351t⟩
theorem c4351t_closed : every (GhostNGram.checkLocal c4351M c4351S 1) c4351t.values = true := by
  decide +kernel
noncomputable def c4351 : VerifiedNonhalting4 := ⟨c4351M,
  GhostNGram.check_neverHalts c4351M c4351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4351t_closed)⟩
noncomputable def c4352M : Machine 4 := unpackMachine4 22147108677
noncomputable def c4352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffffcbf32f3c80c3f0c80f10f34c3c00c03303cf0332
noncomputable def c4352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4352t⟩
theorem c4352t_closed : every (GhostNGram.checkLocal c4352M c4352S 1) c4352t.values = true := by
  decide +kernel
noncomputable def c4352 : VerifiedNonhalting4 := ⟨c4352M,
  GhostNGram.check_neverHalts c4352M c4352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4352t_closed)⟩
noncomputable def c4353M : Machine 4 := unpackMachine4 22211108677
noncomputable def c4353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0c333ffcf20ccbf32ffc83cd0cc40f130f003033c0ff03cf3c32
noncomputable def c4353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4353t⟩
theorem c4353t_closed : every (GhostNGram.checkLocal c4353M c4353S 1) c4353t.values = true := by
  decide +kernel
noncomputable def c4353 : VerifiedNonhalting4 := ⟨c4353M,
  GhostNGram.check_neverHalts c4353M c4353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4353t_closed)⟩
noncomputable def c4354M : Machine 4 := unpackMachine4 22275108677
noncomputable def c4354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffff2fccbcf2030c3cdf0c8f3c00c0c3c03c4332
noncomputable def c4354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4354t⟩
theorem c4354t_closed : every (GhostNGram.checkLocal c4354M c4354S 1) c4354t.values = true := by
  decide +kernel
noncomputable def c4354 : VerifiedNonhalting4 := ⟨c4354M,
  GhostNGram.check_neverHalts c4354M c4354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4354t_closed)⟩
noncomputable def c4355M : Machine 4 := unpackMachine4 22339108677
noncomputable def c4355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff030ccff000fcf2ffc83030cc83cdf0c8f3c00c0c3c03c7f32
noncomputable def c4355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4355t⟩
theorem c4355t_closed : every (GhostNGram.checkLocal c4355M c4355S 1) c4355t.values = true := by
  decide +kernel
noncomputable def c4355 : VerifiedNonhalting4 := ⟨c4355M,
  GhostNGram.check_neverHalts c4355M c4355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4355t_closed)⟩
noncomputable def c4356M : Machine 4 := unpackMachine4 22467108677
noncomputable def c4356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffff2fccbcf203cc3cdf0c8f3c00c0c3c03c4332
noncomputable def c4356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4356t⟩
theorem c4356t_closed : every (GhostNGram.checkLocal c4356M c4356S 1) c4356t.values = true := by
  decide +kernel
noncomputable def c4356 : VerifiedNonhalting4 := ⟨c4356M,
  GhostNGram.check_neverHalts c4356M c4356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4356t_closed)⟩
noncomputable def c4357M : Machine 4 := unpackMachine4 22659108677
noncomputable def c4357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcf3f33fc0f3f3cbff230fc3320f37c3203c403030f0f3c0337f32
noncomputable def c4357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4357t⟩
theorem c4357t_closed : every (GhostNGram.checkLocal c4357M c4357S 1) c4357t.values = true := by
  decide +kernel
noncomputable def c4357 : VerifiedNonhalting4 := ⟨c4357M,
  GhostNGram.check_neverHalts c4357M c4357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4357t_closed)⟩
noncomputable def c4358M : Machine 4 := unpackMachine4 22915108677
noncomputable def c4358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccffffcbcf20fc80f30cc83cdf0c8f3c00c0c3c03c7f32
noncomputable def c4358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4358t⟩
theorem c4358t_closed : every (GhostNGram.checkLocal c4358M c4358S 1) c4358t.values = true := by
  decide +kernel
noncomputable def c4358 : VerifiedNonhalting4 := ⟨c4358M,
  GhostNGram.check_neverHalts c4358M c4358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4358t_closed)⟩
noncomputable def c4359M : Machine 4 := unpackMachine4 22979108677
noncomputable def c4359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff03cfcf2ffc83f30cc83cdf0c8f3c00c0c3c03c7f32
noncomputable def c4359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4359t⟩
theorem c4359t_closed : every (GhostNGram.checkLocal c4359M c4359S 1) c4359t.values = true := by
  decide +kernel
noncomputable def c4359 : VerifiedNonhalting4 := ⟨c4359M,
  GhostNGram.check_neverHalts c4359M c4359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4359t_closed)⟩
noncomputable def c4360M : Machine 4 := unpackMachine4 22147116677
noncomputable def c4360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff3cbff20c0c3cdf0c8f3c00c0c3c03c7f32
noncomputable def c4360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4360t⟩
theorem c4360t_closed : every (GhostNGram.checkLocal c4360M c4360S 1) c4360t.values = true := by
  decide +kernel
noncomputable def c4360 : VerifiedNonhalting4 := ⟨c4360M,
  GhostNGram.check_neverHalts c4360M c4360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4360t_closed)⟩
noncomputable def c4361M : Machine 4 := unpackMachine4 22211116677
noncomputable def c4361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc30333ffcf2f0cbf32ffc80cd00c40f130f003030c0f303cf03cd
noncomputable def c4361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4361t⟩
theorem c4361t_closed : every (GhostNGram.checkLocal c4361M c4361S 1) c4361t.values = true := by
  decide +kernel
noncomputable def c4361 : VerifiedNonhalting4 := ⟨c4361M,
  GhostNGram.check_neverHalts c4361M c4361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4361t_closed)⟩
noncomputable def c4362M : Machine 4 := unpackMachine4 22275116677
noncomputable def c4362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff030ccffffcbf32f3c8303f0c83cd00c8f3c00c0c3c03c4332
noncomputable def c4362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4362t⟩
theorem c4362t_closed : every (GhostNGram.checkLocal c4362M c4362S 1) c4362t.values = true := by
  decide +kernel
noncomputable def c4362 : VerifiedNonhalting4 := ⟨c4362M,
  GhostNGram.check_neverHalts c4362M c4362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4362t_closed)⟩
noncomputable def c4363M : Machine 4 := unpackMachine4 22339116677
noncomputable def c4363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc003f3cbff20c0c3cdf0c8f3c00c0c3c03c7f32
noncomputable def c4363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4363t⟩
theorem c4363t_closed : every (GhostNGram.checkLocal c4363M c4363S 1) c4363t.values = true := by
  decide +kernel
noncomputable def c4363 : VerifiedNonhalting4 := ⟨c4363M,
  GhostNGram.check_neverHalts c4363M c4363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4363t_closed)⟩
noncomputable def c4364M : Machine 4 := unpackMachine4 22467116677
noncomputable def c4364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0f37c320cccc3c00c0cf03fc00f1
noncomputable def c4364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4364t⟩
theorem c4364t_closed : every (GhostNGram.checkLocal c4364M c4364S 1) c4364t.values = true := by
  decide +kernel
noncomputable def c4364 : VerifiedNonhalting4 := ⟨c4364M,
  GhostNGram.check_neverHalts c4364M c4364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4364t_closed)⟩
noncomputable def c4365M : Machine 4 := unpackMachine4 22659116677
noncomputable def c4365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c8fcdf0cbf3203c4ccd00c0c3c3cf03cd
noncomputable def c4365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fc33f0ccccf33fcff3f
noncomputable def c4365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4365tl c4365tr
noncomputable def c4365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4365t⟩
theorem c4365tl_closed : every (GhostNGram.checkLocal c4365M c4365S 1) c4365tl.values = true := by
  decide +kernel
theorem c4365tr_closed : every (GhostNGram.checkLocal c4365M c4365S 1) c4365tr.values = true := by
  decide +kernel
theorem c4365t_closed : every (GhostNGram.checkLocal c4365M c4365S 1) c4365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4365tl c4365tr (by decide +kernel) c4365tl_closed c4365tr_closed
noncomputable def c4365 : VerifiedNonhalting4 := ⟨c4365M,
  GhostNGram.check_neverHalts c4365M c4365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4365t_closed)⟩
noncomputable def c4366M : Machine 4 := unpackMachine4 22851116677
noncomputable def c4366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff3cbff20ccc3cdf0c8f3c00c0c3c03c7f32
noncomputable def c4366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4366t⟩
theorem c4366t_closed : every (GhostNGram.checkLocal c4366M c4366S 1) c4366t.values = true := by
  decide +kernel
noncomputable def c4366 : VerifiedNonhalting4 := ⟨c4366M,
  GhostNGram.check_neverHalts c4366M c4366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4366t_closed)⟩
noncomputable def c4367M : Machine 4 := unpackMachine4 22915116677
noncomputable def c4367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccffffcbcf20fc8333fcc83cdf0c8f3c00c0c3c03c40f2
noncomputable def c4367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4367t⟩
theorem c4367t_closed : every (GhostNGram.checkLocal c4367M c4367S 1) c4367t.values = true := by
  decide +kernel
noncomputable def c4367 : VerifiedNonhalting4 := ⟨c4367M,
  GhostNGram.check_neverHalts c4367M c4367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4367t_closed)⟩
noncomputable def c4368M : Machine 4 := unpackMachine4 22979116677
noncomputable def c4368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff03cfff20ccc3f3fcc83cdf0c8f3c00c0c3c03c7cf2
noncomputable def c4368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4368t⟩
theorem c4368t_closed : every (GhostNGram.checkLocal c4368M c4368S 1) c4368t.values = true := by
  decide +kernel
noncomputable def c4368 : VerifiedNonhalting4 := ⟨c4368M,
  GhostNGram.check_neverHalts c4368M c4368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4368t_closed)⟩
noncomputable def c4369M : Machine 4 := unpackMachine4 21763140677
noncomputable def c4369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff43fd3ff7c3233f40f1f0f4c3c00c3c30f0c7cfd
noncomputable def c4369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4369t⟩
theorem c4369t_closed : every (GhostNGram.checkLocal c4369M c4369S 1) c4369t.values = true := by
  decide +kernel
noncomputable def c4369 : VerifiedNonhalting4 := ⟨c4369M,
  GhostNGram.check_neverHalts c4369M c4369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4369t_closed)⟩
noncomputable def c4370M : Machine 4 := unpackMachine4 21775948677
noncomputable def c4370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffc0fccff333bffdf0cbcce0ff4cf1f3c7c3c00c0c3c03c4ffd
noncomputable def c4370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4370t⟩
theorem c4370t_closed : every (GhostNGram.checkLocal c4370M c4370S 1) c4370t.values = true := by
  decide +kernel
noncomputable def c4370 : VerifiedNonhalting4 := ⟨c4370M,
  GhostNGram.check_neverHalts c4370M c4370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4370t_closed)⟩
noncomputable def c4371M : Machine 4 := unpackMachine4 21763156677
noncomputable def c4371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0c8cff03c403030f03fd
noncomputable def c4371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4371t⟩
theorem c4371t_closed : every (GhostNGram.checkLocal c4371M c4371S 1) c4371t.values = true := by
  decide +kernel
noncomputable def c4371 : VerifiedNonhalting4 := ⟨c4371M,
  GhostNGram.check_neverHalts c4371M c4371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4371t_closed)⟩
noncomputable def c4372M : Machine 4 := unpackMachine4 21807972677
noncomputable def c4372tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cff40ff13c3f403fd0cff03ffc000c00ff00c0f000f1
noncomputable def c4372tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffff0c3fff0fffcffcfffe3c0c8f0fe3cffbf03f
noncomputable def c4372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c4372tl c4372tr
noncomputable def c4372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4372t⟩
theorem c4372tl_closed : every (GhostNGram.checkLocal c4372M c4372S 2) c4372tl.values = true := by
  decide +kernel
theorem c4372tr_closed : every (GhostNGram.checkLocal c4372M c4372S 2) c4372tr.values = true := by
  decide +kernel
theorem c4372t_closed : every (GhostNGram.checkLocal c4372M c4372S 2) c4372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c4372tl c4372tr (by decide +kernel) c4372tl_closed c4372tr_closed
noncomputable def c4372 : VerifiedNonhalting4 := ⟨c4372M,
  GhostNGram.check_neverHalts c4372M c4372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4372t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
