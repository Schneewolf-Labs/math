import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c3620M : Machine 4 := unpackMachine4 7727668677
noncomputable def c3620tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff000f10fcf0ff3c0cff0333c3ccf0f03c000c0303c00cf00f3c
noncomputable def c3620tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c8f0f23fff4f032fc0c8f3fd03ff403fd0c3f4f0fd0cff43ffd
noncomputable def c3620tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c3620tll c3620tlr
noncomputable def c3620trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cff80ffe3c3f803fe0cff83ff23ffcbf3f20cfc8f3f203fcbfff2
noncomputable def c3620trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3cf3cffcf3c3fcf3c33ff0cf3fffbf00f0c33c33cf
noncomputable def c3620tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c3620trl c3620trr
noncomputable def c3620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c3620tl c3620tr
noncomputable def c3620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3620t⟩
theorem c3620tll_closed : every (GhostNGram.checkLocal c3620M c3620S 2) c3620tll.values = true := by
  decide +kernel
theorem c3620tlr_closed : every (GhostNGram.checkLocal c3620M c3620S 2) c3620tlr.values = true := by
  decide +kernel
theorem c3620tl_closed : every (GhostNGram.checkLocal c3620M c3620S 2) c3620tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c3620tll c3620tlr (by decide +kernel) c3620tll_closed c3620tlr_closed
theorem c3620trl_closed : every (GhostNGram.checkLocal c3620M c3620S 2) c3620trl.values = true := by
  decide +kernel
theorem c3620trr_closed : every (GhostNGram.checkLocal c3620M c3620S 2) c3620trr.values = true := by
  decide +kernel
theorem c3620tr_closed : every (GhostNGram.checkLocal c3620M c3620S 2) c3620tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c3620trl c3620trr (by decide +kernel) c3620trl_closed c3620trr_closed
theorem c3620t_closed : every (GhostNGram.checkLocal c3620M c3620S 2) c3620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c3620tl c3620tr (by decide +kernel) c3620tl_closed c3620tr_closed
noncomputable def c3620 : VerifiedNonhalting4 := ⟨c3620M,
  GhostNGram.check_neverHalts c3620M c3620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3620t_closed)⟩
noncomputable def c3621M : Machine 4 := unpackMachine4 14127668677
noncomputable def c3621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefff8cfdf3f7c3c00c0c3c03c7c32
noncomputable def c3621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3621t⟩
theorem c3621t_closed : every (GhostNGram.checkLocal c3621M c3621S 1) c3621t.values = true := by
  decide +kernel
noncomputable def c3621 : VerifiedNonhalting4 := ⟨c3621M,
  GhostNGram.check_neverHalts c3621M c3621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3621t_closed)⟩
noncomputable def c3622M : Machine 4 := unpackMachine4 15407668677
noncomputable def c3622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c3100c3c3030f00f1
noncomputable def c3622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcffe33fbcfe0ffbffe
noncomputable def c3622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3622tl c3622tr
noncomputable def c3622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3622t⟩
theorem c3622tl_closed : every (GhostNGram.checkLocal c3622M c3622S 1) c3622tl.values = true := by
  decide +kernel
theorem c3622tr_closed : every (GhostNGram.checkLocal c3622M c3622S 1) c3622tr.values = true := by
  decide +kernel
theorem c3622t_closed : every (GhostNGram.checkLocal c3622M c3622S 1) c3622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3622tl c3622tr (by decide +kernel) c3622tl_closed c3622tr_closed
noncomputable def c3622 : VerifiedNonhalting4 := ⟨c3622M,
  GhostNGram.check_neverHalts c3622M c3622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3622t_closed)⟩
noncomputable def c3623M : Machine 4 := unpackMachine4 21807668677
noncomputable def c3623tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc8fffd3c0c80ffd0cff4f3fd0fff4f0fd03fc430fd0fff000300c0f033fc003c403fd
noncomputable def c3623tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fff3fffcf3fffc3fc33fffcffc30ff3fffbf03f03ff803fe0cff8f3fe0fff8f0ff
noncomputable def c3623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c3623tl c3623tr
noncomputable def c3623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3623t⟩
theorem c3623tl_closed : every (GhostNGram.checkLocal c3623M c3623S 2) c3623tl.values = true := by
  decide +kernel
theorem c3623tr_closed : every (GhostNGram.checkLocal c3623M c3623S 2) c3623tr.values = true := by
  decide +kernel
theorem c3623t_closed : every (GhostNGram.checkLocal c3623M c3623S 2) c3623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c3623tl c3623tr (by decide +kernel) c3623tl_closed c3623tr_closed
noncomputable def c3623 : VerifiedNonhalting4 := ⟨c3623M,
  GhostNGram.check_neverHalts c3623M c3623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3623t_closed)⟩
noncomputable def c3624M : Machine 4 := unpackMachine4 23087668677
noncomputable def c3624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfff0c83fe03c403030f0cfd
noncomputable def c3624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3624t⟩
theorem c3624t_closed : every (GhostNGram.checkLocal c3624M c3624S 1) c3624t.values = true := by
  decide +kernel
noncomputable def c3624 : VerifiedNonhalting4 := ⟨c3624M,
  GhostNGram.check_neverHalts c3624M c3624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3624t_closed)⟩
noncomputable def c3625M : Machine 4 := unpackMachine4 255668677
noncomputable def c3625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0fe0ff8cfd00c0c3c03c7c32
noncomputable def c3625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3625t⟩
theorem c3625t_closed : every (GhostNGram.checkLocal c3625M c3625S 1) c3625t.values = true := by
  decide +kernel
noncomputable def c3625 : VerifiedNonhalting4 := ⟨c3625M,
  GhostNGram.check_neverHalts c3625M c3625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3625t_closed)⟩
noncomputable def c3626M : Machine 4 := unpackMachine4 447668677
noncomputable def c3626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0f0fcf2f0cbf32ffc80f133f4c3c00c03303cf0ffd
noncomputable def c3626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3626t⟩
theorem c3626t_closed : every (GhostNGram.checkLocal c3626M c3626S 1) c3626t.values = true := by
  decide +kernel
noncomputable def c3626 : VerifiedNonhalting4 := ⟨c3626M,
  GhostNGram.check_neverHalts c3626M c3626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3626t_closed)⟩
noncomputable def c3627M : Machine 4 := unpackMachine4 575668677
noncomputable def c3627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0f0fcf20ccbf32ffc8cfd3ff4f3c00c0c3c03c7c32
noncomputable def c3627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3627t⟩
theorem c3627t_closed : every (GhostNGram.checkLocal c3627M c3627S 1) c3627t.values = true := by
  decide +kernel
noncomputable def c3627 : VerifiedNonhalting4 := ⟨c3627M,
  GhostNGram.check_neverHalts c3627M c3627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3627t_closed)⟩
noncomputable def c3628M : Machine 4 := unpackMachine4 639668677
noncomputable def c3628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c3c30ffbcf2ffc8003f0c8cfd3ff4f3c00c0c3c03c7f32
noncomputable def c3628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3628t⟩
theorem c3628t_closed : every (GhostNGram.checkLocal c3628M c3628S 1) c3628t.values = true := by
  decide +kernel
noncomputable def c3628 : VerifiedNonhalting4 := ⟨c3628M,
  GhostNGram.check_neverHalts c3628M c3628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3628t_closed)⟩
noncomputable def c3629M : Machine 4 := unpackMachine4 831668677
noncomputable def c3629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc320ff8cfd00c0c3c03c4ffd
noncomputable def c3629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3629t⟩
theorem c3629t_closed : every (GhostNGram.checkLocal c3629M c3629S 1) c3629t.values = true := by
  decide +kernel
noncomputable def c3629 : VerifiedNonhalting4 := ⟨c3629M,
  GhostNGram.check_neverHalts c3629M c3629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3629t_closed)⟩
noncomputable def c3630M : Machine 4 := unpackMachine4 1279668677
noncomputable def c3630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f3f0c83fe03c403030f0cfd
noncomputable def c3630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3630t⟩
theorem c3630t_closed : every (GhostNGram.checkLocal c3630M c3630S 1) c3630t.values = true := by
  decide +kernel
noncomputable def c3630 : VerifiedNonhalting4 := ⟨c3630M,
  GhostNGram.check_neverHalts c3630M c3630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3630t_closed)⟩
noncomputable def c3631M : Machine 4 := unpackMachine4 1286076677
noncomputable def c3631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c3f00f1c3c7c3c00c303030f00fc
noncomputable def c3631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3cc0e33f7cfdf0c83cf
noncomputable def c3631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3631tl c3631tr
noncomputable def c3631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3631t⟩
theorem c3631tl_closed : every (GhostNGram.checkLocal c3631M c3631S 1) c3631tl.values = true := by
  decide +kernel
theorem c3631tr_closed : every (GhostNGram.checkLocal c3631M c3631S 1) c3631tr.values = true := by
  decide +kernel
theorem c3631t_closed : every (GhostNGram.checkLocal c3631M c3631S 1) c3631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3631tl c3631tr (by decide +kernel) c3631tl_closed c3631tr_closed
noncomputable def c3631 : VerifiedNonhalting4 := ⟨c3631M,
  GhostNGram.check_neverHalts c3631M c3631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3631t_closed)⟩
noncomputable def c3632M : Machine 4 := unpackMachine4 1292476677
noncomputable def c3632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c40fc00c0c3cf0f30fc
noncomputable def c3632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3cc0ef3f7032f0c83cf
noncomputable def c3632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3632tl c3632tr
noncomputable def c3632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3632t⟩
theorem c3632tl_closed : every (GhostNGram.checkLocal c3632M c3632S 1) c3632tl.values = true := by
  decide +kernel
theorem c3632tr_closed : every (GhostNGram.checkLocal c3632M c3632S 1) c3632tr.values = true := by
  decide +kernel
theorem c3632t_closed : every (GhostNGram.checkLocal c3632M c3632S 1) c3632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3632tl c3632tr (by decide +kernel) c3632tl_closed c3632tr_closed
noncomputable def c3632 : VerifiedNonhalting4 := ⟨c3632M,
  GhostNGram.check_neverHalts c3632M c3632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3632t_closed)⟩
noncomputable def c3633M : Machine 4 := unpackMachine4 1308476677
noncomputable def c3633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc320038c0e03c4cfd00c0c3c03f0032
noncomputable def c3633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3633t⟩
theorem c3633t_closed : every (GhostNGram.checkLocal c3633M c3633S 1) c3633t.values = true := by
  decide +kernel
noncomputable def c3633 : VerifiedNonhalting4 := ⟨c3633M,
  GhostNGram.check_neverHalts c3633M c3633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3633t_closed)⟩
noncomputable def c3634M : Machine 4 := unpackMachine4 1311676677
noncomputable def c3634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff0c8c0e003c0f100c0c3c03f0cfd
noncomputable def c3634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3634t⟩
theorem c3634t_closed : every (GhostNGram.checkLocal c3634M c3634S 1) c3634t.values = true := by
  decide +kernel
noncomputable def c3634 : VerifiedNonhalting4 := ⟨c3634M,
  GhostNGram.check_neverHalts c3634M c3634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3634t_closed)⟩
noncomputable def c3635M : Machine 4 := unpackMachine4 1318076677
noncomputable def c3635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f7c3230f80fc00c3c3030f00f1
noncomputable def c3635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3635t⟩
theorem c3635t_closed : every (GhostNGram.checkLocal c3635M c3635S 1) c3635t.values = true := by
  decide +kernel
noncomputable def c3635 : VerifiedNonhalting4 := ⟨c3635M,
  GhostNGram.check_neverHalts c3635M c3635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3635t_closed)⟩
noncomputable def c3636M : Machine 4 := unpackMachine4 1321276677
noncomputable def c3636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3cc3ef3f7c320f3f0f1f0c40f103f0030f0c0c3cc3f0cfd
noncomputable def c3636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3636t⟩
theorem c3636t_closed : every (GhostNGram.checkLocal c3636M c3636S 1) c3636t.values = true := by
  decide +kernel
noncomputable def c3636 : VerifiedNonhalting4 := ⟨c3636M,
  GhostNGram.check_neverHalts c3636M c3636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3636t_closed)⟩
noncomputable def c3637M : Machine 4 := unpackMachine4 1324476677
noncomputable def c3637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc3230f80f100c0c3c03f0cfd
noncomputable def c3637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3637t⟩
theorem c3637t_closed : every (GhostNGram.checkLocal c3637M c3637S 1) c3637t.values = true := by
  decide +kernel
noncomputable def c3637 : VerifiedNonhalting4 := ⟨c3637M,
  GhostNGram.check_neverHalts c3637M c3637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3637t_closed)⟩
noncomputable def c3638M : Machine 4 := unpackMachine4 1334076677
noncomputable def c3638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc3230f80f100c0c3c03f0cfd
noncomputable def c3638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3638t⟩
theorem c3638t_closed : every (GhostNGram.checkLocal c3638M c3638S 1) c3638t.values = true := by
  decide +kernel
noncomputable def c3638 : VerifiedNonhalting4 := ⟨c3638M,
  GhostNGram.check_neverHalts c3638M c3638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3638t_closed)⟩
noncomputable def c3639M : Machine 4 := unpackMachine4 1340476677
noncomputable def c3639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c80f10fc4cfd33f03fc00c0c3c03f0ffc
noncomputable def c3639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0ff8ffefff8cfe30fbc3e03fbcfe
noncomputable def c3639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3639tl c3639tr
noncomputable def c3639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3639t⟩
theorem c3639tl_closed : every (GhostNGram.checkLocal c3639M c3639S 1) c3639tl.values = true := by
  decide +kernel
theorem c3639tr_closed : every (GhostNGram.checkLocal c3639M c3639S 1) c3639tr.values = true := by
  decide +kernel
theorem c3639t_closed : every (GhostNGram.checkLocal c3639M c3639S 1) c3639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3639tl c3639tr (by decide +kernel) c3639tl_closed c3639tr_closed
noncomputable def c3639 : VerifiedNonhalting4 := ⟨c3639M,
  GhostNGram.check_neverHalts c3639M c3639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3639t_closed)⟩
noncomputable def c3640M : Machine 4 := unpackMachine4 2818876677
noncomputable def c3640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f0fc32030c00f03f40f100f4c3c00c0c3000c4cfd
noncomputable def c3640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3640t⟩
theorem c3640t_closed : every (GhostNGram.checkLocal c3640M c3640S 1) c3640t.values = true := by
  decide +kernel
noncomputable def c3640 : VerifiedNonhalting4 := ⟨c3640M,
  GhostNGram.check_neverHalts c3640M c3640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3640t_closed)⟩
noncomputable def c3641M : Machine 4 := unpackMachine4 2946876677
noncomputable def c3641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffc83c3fcc8ffdf0cbcf233f40f103f4c3c00c03303cf03fd
noncomputable def c3641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3641t⟩
theorem c3641t_closed : every (GhostNGram.checkLocal c3641M c3641S 1) c3641t.values = true := by
  decide +kernel
noncomputable def c3641 : VerifiedNonhalting4 := ⟨c3641M,
  GhostNGram.check_neverHalts c3641M c3641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3641t_closed)⟩
noncomputable def c3642M : Machine 4 := unpackMachine4 3074876677
noncomputable def c3642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffc83c3fccbc320ccbcf20ff40fd33f4f3c00c0c3c03c4ffd
noncomputable def c3642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3642t⟩
theorem c3642t_closed : every (GhostNGram.checkLocal c3642M c3642S 1) c3642t.values = true := by
  decide +kernel
noncomputable def c3642 : VerifiedNonhalting4 := ⟨c3642M,
  GhostNGram.check_neverHalts c3642M c3642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3642t_closed)⟩
noncomputable def c3643M : Machine 4 := unpackMachine4 3138876677
noncomputable def c3643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3030f0fff2fccbcf2000cffd33f43fd03c403030f0f3c03f7c32
noncomputable def c3643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3643t⟩
theorem c3643t_closed : every (GhostNGram.checkLocal c3643M c3643S 1) c3643t.values = true := by
  decide +kernel
noncomputable def c3643 : VerifiedNonhalting4 := ⟨c3643M,
  GhostNGram.check_neverHalts c3643M c3643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3643t_closed)⟩
noncomputable def c3644M : Machine 4 := unpackMachine4 3458876677
noncomputable def c3644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f7c3203f70fd33f40f1c3c4c3c00c0c30c0c703d
noncomputable def c3644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3fff3f03f3f3f3cc3f33fccccf
noncomputable def c3644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c3644tl c3644tr
noncomputable def c3644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3644t⟩
theorem c3644tl_closed : every (GhostNGram.checkLocal c3644M c3644S 1) c3644tl.values = true := by
  decide +kernel
theorem c3644tr_closed : every (GhostNGram.checkLocal c3644M c3644S 1) c3644tr.values = true := by
  decide +kernel
theorem c3644t_closed : every (GhostNGram.checkLocal c3644M c3644S 1) c3644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c3644tl c3644tr (by decide +kernel) c3644tl_closed c3644tr_closed
noncomputable def c3644 : VerifiedNonhalting4 := ⟨c3644M,
  GhostNGram.check_neverHalts c3644M c3644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3644t_closed)⟩
noncomputable def c3645M : Machine 4 := unpackMachine4 3852476677
noncomputable def c3645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff0c800e0338cfd00c0c3c03c4032
noncomputable def c3645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3645t⟩
theorem c3645t_closed : every (GhostNGram.checkLocal c3645M c3645S 1) c3645t.values = true := by
  decide +kernel
noncomputable def c3645 : VerifiedNonhalting4 := ⟨c3645M,
  GhostNGram.check_neverHalts c3645M c3645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3645t_closed)⟩
noncomputable def c3646M : Machine 4 := unpackMachine4 3855676677
noncomputable def c3646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff0c80ce003ccfd00c0c3c03c4032
noncomputable def c3646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3646t⟩
theorem c3646t_closed : every (GhostNGram.checkLocal c3646M c3646S 1) c3646t.values = true := by
  decide +kernel
noncomputable def c3646 : VerifiedNonhalting4 := ⟨c3646M,
  GhostNGram.check_neverHalts c3646M c3646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3646t_closed)⟩
noncomputable def c3647M : Machine 4 := unpackMachine4 3862076677
noncomputable def c3647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf383cfffcbf32f3c80ce3ff40f133f4c3c00c03303cf3c32
noncomputable def c3647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3647t⟩
theorem c3647t_closed : every (GhostNGram.checkLocal c3647M c3647S 1) c3647t.values = true := by
  decide +kernel
noncomputable def c3647 : VerifiedNonhalting4 := ⟨c3647M,
  GhostNGram.check_neverHalts c3647M c3647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3647t_closed)⟩
noncomputable def c3648M : Machine 4 := unpackMachine4 3868476677
noncomputable def c3648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf383cfffcbf32f3c80cef0c8cfd3ff4f3c00c0c3c03c4332
noncomputable def c3648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3648t⟩
theorem c3648t_closed : every (GhostNGram.checkLocal c3648M c3648S 1) c3648t.values = true := by
  decide +kernel
noncomputable def c3648 : VerifiedNonhalting4 := ⟨c3648M,
  GhostNGram.check_neverHalts c3648M c3648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3648t_closed)⟩
noncomputable def c3649M : Machine 4 := unpackMachine4 3878076677
noncomputable def c3649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cff0c80fe03c403030f0cfd
noncomputable def c3649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3649t⟩
theorem c3649t_closed : every (GhostNGram.checkLocal c3649M c3649S 1) c3649t.values = true := by
  decide +kernel
noncomputable def c3649 : VerifiedNonhalting4 := ⟨c3649M,
  GhostNGram.check_neverHalts c3649M c3649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3649t_closed)⟩
noncomputable def c3650M : Machine 4 := unpackMachine4 3881276677
noncomputable def c3650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cff0c803e03f80f130f4c3c00c3c3030c4cfd
noncomputable def c3650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3650t⟩
theorem c3650t_closed : every (GhostNGram.checkLocal c3650M c3650S 1) c3650t.values = true := by
  decide +kernel
noncomputable def c3650 : VerifiedNonhalting4 := ⟨c3650M,
  GhostNGram.check_neverHalts c3650M c3650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3650t_closed)⟩
noncomputable def c3651M : Machine 4 := unpackMachine4 3884476677
noncomputable def c3651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc3e03f8cfd00c0c3c03c7c32
noncomputable def c3651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3651t⟩
theorem c3651t_closed : every (GhostNGram.checkLocal c3651M c3651S 1) c3651t.values = true := by
  decide +kernel
noncomputable def c3651 : VerifiedNonhalting4 := ⟨c3651M,
  GhostNGram.check_neverHalts c3651M c3651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3651t_closed)⟩
noncomputable def c3652M : Machine 4 := unpackMachine4 3887676677
noncomputable def c3652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd33c7cf133f40f100c0c3cf0f30f1
noncomputable def c3652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3cc0ff0c80fec3f83cf
noncomputable def c3652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3652tl c3652tr
noncomputable def c3652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3652t⟩
theorem c3652tl_closed : every (GhostNGram.checkLocal c3652M c3652S 1) c3652tl.values = true := by
  decide +kernel
theorem c3652tr_closed : every (GhostNGram.checkLocal c3652M c3652S 1) c3652tr.values = true := by
  decide +kernel
theorem c3652t_closed : every (GhostNGram.checkLocal c3652M c3652S 1) c3652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3652tl c3652tr (by decide +kernel) c3652tl_closed c3652tr_closed
noncomputable def c3652 : VerifiedNonhalting4 := ⟨c3652M,
  GhostNGram.check_neverHalts c3652M c3652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3652t_closed)⟩
noncomputable def c3653M : Machine 4 := unpackMachine4 3894076677
noncomputable def c3653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0ffbffe03fbc32f0fbcfe0fc4ffc03c4c3c00c03f033f0cfd
noncomputable def c3653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3653t⟩
theorem c3653t_closed : every (GhostNGram.checkLocal c3653M c3653S 1) c3653t.values = true := by
  decide +kernel
noncomputable def c3653 : VerifiedNonhalting4 := ⟨c3653M,
  GhostNGram.check_neverHalts c3653M c3653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3653t_closed)⟩
noncomputable def c3654M : Machine 4 := unpackMachine4 3897276677
noncomputable def c3654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc32f0f80fe03c43f100c0c3c33f0cfd
noncomputable def c3654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3654t⟩
theorem c3654t_closed : every (GhostNGram.checkLocal c3654M c3654S 1) c3654t.values = true := by
  decide +kernel
noncomputable def c3654 : VerifiedNonhalting4 := ⟨c3654M,
  GhostNGram.check_neverHalts c3654M c3654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3654t_closed)⟩
noncomputable def c3655M : Machine 4 := unpackMachine4 3900476677
noncomputable def c3655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c83f133f4ffc00c0c3c33f00f1
noncomputable def c3655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cffefffbcfef0f80fe33f83fe
noncomputable def c3655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3655tl c3655tr
noncomputable def c3655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3655t⟩
theorem c3655tl_closed : every (GhostNGram.checkLocal c3655M c3655S 1) c3655tl.values = true := by
  decide +kernel
theorem c3655tr_closed : every (GhostNGram.checkLocal c3655M c3655S 1) c3655tr.values = true := by
  decide +kernel
theorem c3655t_closed : every (GhostNGram.checkLocal c3655M c3655S 1) c3655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3655tl c3655tr (by decide +kernel) c3655tl_closed c3655tr_closed
noncomputable def c3655 : VerifiedNonhalting4 := ⟨c3655M,
  GhostNGram.check_neverHalts c3655M c3655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3655t_closed)⟩
noncomputable def c3656M : Machine 4 := unpackMachine4 5186876677
noncomputable def c3656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf000c00f033ccfd00c0c3c03c7c32
noncomputable def c3656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3656t⟩
theorem c3656t_closed : every (GhostNGram.checkLocal c3656M c3656S 1) c3656t.values = true := by
  decide +kernel
noncomputable def c3656 : VerifiedNonhalting4 := ⟨c3656M,
  GhostNGram.check_neverHalts c3656M c3656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3656t_closed)⟩
noncomputable def c3657M : Machine 4 := unpackMachine4 5250876677
noncomputable def c3657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c3c3f0c8003003c0f103f4c3c00c0c3000c4cfd
noncomputable def c3657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3657t⟩
theorem c3657t_closed : every (GhostNGram.checkLocal c3657M c3657S 1) c3657t.values = true := by
  decide +kernel
noncomputable def c3657 : VerifiedNonhalting4 := ⟨c3657M,
  GhostNGram.check_neverHalts c3657M c3657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3657t_closed)⟩
noncomputable def c3658M : Machine 4 := unpackMachine4 5314876677
noncomputable def c3658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c003003c0cf33f403200c0c3c03c7c32
noncomputable def c3658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3658t⟩
theorem c3658t_closed : every (GhostNGram.checkLocal c3658M c3658S 1) c3658t.values = true := by
  decide +kernel
noncomputable def c3658 : VerifiedNonhalting4 := ⟨c3658M,
  GhostNGram.check_neverHalts c3658M c3658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3658t_closed)⟩
noncomputable def c3659M : Machine 4 := unpackMachine4 5506876677
noncomputable def c3659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf000c00f033ccfd00c0c3c03c7c32
noncomputable def c3659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3659t⟩
theorem c3659t_closed : every (GhostNGram.checkLocal c3659M c3659S 1) c3659t.values = true := by
  decide +kernel
noncomputable def c3659 : VerifiedNonhalting4 := ⟨c3659M,
  GhostNGram.check_neverHalts c3659M c3659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3659t_closed)⟩
noncomputable def c3660M : Machine 4 := unpackMachine4 5634876677
noncomputable def c3660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c003003c0cf33f403200c0c3c03c7c32
noncomputable def c3660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3660t⟩
theorem c3660t_closed : every (GhostNGram.checkLocal c3660M c3660S 1) c3660t.values = true := by
  decide +kernel
noncomputable def c3660 : VerifiedNonhalting4 := ⟨c3660M,
  GhostNGram.check_neverHalts c3660M c3660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3660t_closed)⟩
noncomputable def c3661M : Machine 4 := unpackMachine4 5890876677
noncomputable def c3661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3fc3200cc00f30c40f100c3c3030f0cfd
noncomputable def c3661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3661t⟩
theorem c3661t_closed : every (GhostNGram.checkLocal c3661M c3661S 1) c3661t.values = true := by
  decide +kernel
noncomputable def c3661 : VerifiedNonhalting4 := ⟨c3661M,
  GhostNGram.check_neverHalts c3661M c3661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3661t_closed)⟩
noncomputable def c3662M : Machine 4 := unpackMachine4 6210876677
noncomputable def c3662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf00cc00f033ccfd00c0c3c03c7c32
noncomputable def c3662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3662t⟩
theorem c3662t_closed : every (GhostNGram.checkLocal c3662M c3662S 1) c3662t.values = true := by
  decide +kernel
noncomputable def c3662 : VerifiedNonhalting4 := ⟨c3662M,
  GhostNGram.check_neverHalts c3662M c3662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3662t_closed)⟩
noncomputable def c3663M : Machine 4 := unpackMachine4 7682876677
noncomputable def c3663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc83cff0cbf32f3c80f133f4c3c00c03303cf0ffd
noncomputable def c3663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3663t⟩
theorem c3663t_closed : every (GhostNGram.checkLocal c3663M c3663S 1) c3663t.values = true := by
  decide +kernel
noncomputable def c3663 : VerifiedNonhalting4 := ⟨c3663M,
  GhostNGram.check_neverHalts c3663M c3663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3663t_closed)⟩
noncomputable def c3664M : Machine 4 := unpackMachine4 9346876677
noncomputable def c3664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f3c0cc4ff000c033033c0c3c
noncomputable def c3664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fff20f0ff320ff4ffdf0cbcf2
noncomputable def c3664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3664tl c3664tr
noncomputable def c3664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3664t⟩
theorem c3664tl_closed : every (GhostNGram.checkLocal c3664M c3664S 1) c3664tl.values = true := by
  decide +kernel
theorem c3664tr_closed : every (GhostNGram.checkLocal c3664M c3664S 1) c3664tr.values = true := by
  decide +kernel
theorem c3664t_closed : every (GhostNGram.checkLocal c3664M c3664S 1) c3664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3664tl c3664tr (by decide +kernel) c3664tl_closed c3664tr_closed
noncomputable def c3664 : VerifiedNonhalting4 := ⟨c3664M,
  GhostNGram.check_neverHalts c3664M c3664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3664t_closed)⟩
noncomputable def c3665M : Machine 4 := unpackMachine4 9474876677
noncomputable def c3665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f433103c4c3c00c0cf03fc0f3c
noncomputable def c3665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fff20f0ff323ff7c320ccbcf2
noncomputable def c3665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3665tl c3665tr
noncomputable def c3665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3665t⟩
theorem c3665tl_closed : every (GhostNGram.checkLocal c3665M c3665S 1) c3665tl.values = true := by
  decide +kernel
theorem c3665tr_closed : every (GhostNGram.checkLocal c3665M c3665S 1) c3665tr.values = true := by
  decide +kernel
theorem c3665t_closed : every (GhostNGram.checkLocal c3665M c3665S 1) c3665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3665tl c3665tr (by decide +kernel) c3665tl_closed c3665tr_closed
noncomputable def c3665 : VerifiedNonhalting4 := ⟨c3665M,
  GhostNGram.check_neverHalts c3665M c3665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3665t_closed)⟩
noncomputable def c3666M : Machine 4 := unpackMachine4 10242876677
noncomputable def c3666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc83cf0ccbf32f3c8cfd3ff4f3c00c0c3c03c7c32
noncomputable def c3666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3666t⟩
theorem c3666t_closed : every (GhostNGram.checkLocal c3666M c3666S 1) c3666t.values = true := by
  decide +kernel
noncomputable def c3666 : VerifiedNonhalting4 := ⟨c3666M,
  GhostNGram.check_neverHalts c3666M c3666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3666t_closed)⟩
noncomputable def c3667M : Machine 4 := unpackMachine4 11906876677
noncomputable def c3667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c3cffccbcf2ffc8cfd3ff4f3c00c0c3c03c7c32
noncomputable def c3667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3667t⟩
theorem c3667t_closed : every (GhostNGram.checkLocal c3667M c3667S 1) c3667t.values = true := by
  decide +kernel
noncomputable def c3667 : VerifiedNonhalting4 := ⟨c3667M,
  GhostNGram.check_neverHalts c3667M c3667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3667t_closed)⟩
noncomputable def c3668M : Machine 4 := unpackMachine4 12034876677
noncomputable def c3668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030f3fcf2f0cbf32ffc8cfd3ff4f3c00c0c3c03c4032
noncomputable def c3668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3668t⟩
theorem c3668t_closed : every (GhostNGram.checkLocal c3668M c3668S 1) c3668t.values = true := by
  decide +kernel
noncomputable def c3668 : VerifiedNonhalting4 := ⟨c3668M,
  GhostNGram.check_neverHalts c3668M c3668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3668t_closed)⟩
noncomputable def c3669M : Machine 4 := unpackMachine4 12610876677
noncomputable def c3669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc3cffccbcf2ffc8cfd3ff4f3c00c0c3c03c7c32
noncomputable def c3669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3669t⟩
theorem c3669t_closed : every (GhostNGram.checkLocal c3669M c3669S 1) c3669t.values = true := by
  decide +kernel
noncomputable def c3669 : VerifiedNonhalting4 := ⟨c3669M,
  GhostNGram.check_neverHalts c3669M c3669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3669t_closed)⟩
noncomputable def c3670M : Machine 4 := unpackMachine4 14086076677
noncomputable def c3670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffc3233f7cfdf038cf1f3f00f1f0f0030c0c0c3c33f3cf1
noncomputable def c3670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3670t⟩
theorem c3670t_closed : every (GhostNGram.checkLocal c3670M c3670S 1) c3670t.values = true := by
  decide +kernel
noncomputable def c3670 : VerifiedNonhalting4 := ⟨c3670M,
  GhostNGram.check_neverHalts c3670M c3670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3670t_closed)⟩
noncomputable def c3671M : Machine 4 := unpackMachine4 14092476677
noncomputable def c3671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffc32f3f7032f03bcf103c4cf133f003030f3c3cf3f0cfd
noncomputable def c3671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3671t⟩
theorem c3671t_closed : every (GhostNGram.checkLocal c3671M c3671S 1) c3671t.values = true := by
  decide +kernel
noncomputable def c3671 : VerifiedNonhalting4 := ⟨c3671M,
  GhostNGram.check_neverHalts c3671M c3671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3671t_closed)⟩
noncomputable def c3672M : Machine 4 := unpackMachine4 14102076677
noncomputable def c3672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc32f0380f100c0c3c33f0cfd
noncomputable def c3672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3672t⟩
theorem c3672t_closed : every (GhostNGram.checkLocal c3672M c3672S 1) c3672t.values = true := by
  decide +kernel
noncomputable def c3672 : VerifiedNonhalting4 := ⟨c3672M,
  GhostNGram.check_neverHalts c3672M c3672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3672t_closed)⟩
noncomputable def c3673M : Machine 4 := unpackMachine4 14105276677
noncomputable def c3673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc32f0380ff03c4c3d00c0c3c33f0cfd
noncomputable def c3673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3673t⟩
theorem c3673t_closed : every (GhostNGram.checkLocal c3673M c3673S 1) c3673t.values = true := by
  decide +kernel
noncomputable def c3673 : VerifiedNonhalting4 := ⟨c3673M,
  GhostNGram.check_neverHalts c3673M c3673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3673t_closed)⟩
noncomputable def c3674M : Machine 4 := unpackMachine4 14108476677
noncomputable def c3674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e0fffc320038c0e03c4cfd00c0c3c33f0032
noncomputable def c3674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3674t⟩
theorem c3674t_closed : every (GhostNGram.checkLocal c3674M c3674S 1) c3674t.values = true := by
  decide +kernel
noncomputable def c3674 : VerifiedNonhalting4 := ⟨c3674M,
  GhostNGram.check_neverHalts c3674M c3674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3674t_closed)⟩
noncomputable def c3675M : Machine 4 := unpackMachine4 14111676677
noncomputable def c3675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc32f038c3f33f00f100c3c3030f0cfd
noncomputable def c3675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3675t⟩
theorem c3675t_closed : every (GhostNGram.checkLocal c3675M c3675S 1) c3675t.values = true := by
  decide +kernel
noncomputable def c3675 : VerifiedNonhalting4 := ⟨c3675M,
  GhostNGram.check_neverHalts c3675M c3675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3675t_closed)⟩
noncomputable def c3676M : Machine 4 := unpackMachine4 14118076677
noncomputable def c3676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3ef3f7c320fffcfc03c4c3c00c3c3033f0cfd
noncomputable def c3676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3676t⟩
theorem c3676t_closed : every (GhostNGram.checkLocal c3676M c3676S 1) c3676t.values = true := by
  decide +kernel
noncomputable def c3676 : VerifiedNonhalting4 := ⟨c3676M,
  GhostNGram.check_neverHalts c3676M c3676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3676t_closed)⟩
noncomputable def c3677M : Machine 4 := unpackMachine4 14121276677
noncomputable def c3677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fbcfdf0c83ff03c7cfcf0c4c3c00c3c3033f0cfd
noncomputable def c3677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3677t⟩
theorem c3677t_closed : every (GhostNGram.checkLocal c3677M c3677S 1) c3677t.values = true := by
  decide +kernel
noncomputable def c3677 : VerifiedNonhalting4 := ⟨c3677M,
  GhostNGram.check_neverHalts c3677M c3677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3677t_closed)⟩
noncomputable def c3678M : Machine 4 := unpackMachine4 14124476677
noncomputable def c3678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0cbc3e0ffc0f133f4cfc00c0c3cf3f3cfd
noncomputable def c3678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3678t⟩
theorem c3678t_closed : every (GhostNGram.checkLocal c3678M c3678S 1) c3678t.values = true := by
  decide +kernel
noncomputable def c3678 : VerifiedNonhalting4 := ⟨c3678M,
  GhostNGram.check_neverHalts c3678M c3678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3678t_closed)⟩
noncomputable def c3679M : Machine 4 := unpackMachine4 14134076677
noncomputable def c3679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc32f0f80f100c0c3c33f0cfd
noncomputable def c3679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3679t⟩
theorem c3679t_closed : every (GhostNGram.checkLocal c3679M c3679S 1) c3679t.values = true := by
  decide +kernel
noncomputable def c3679 : VerifiedNonhalting4 := ⟨c3679M,
  GhostNGram.check_neverHalts c3679M c3679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3679t_closed)⟩
noncomputable def c3680M : Machine 4 := unpackMachine4 14137276677
noncomputable def c3680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc32f0f80f100c0c3c33f0cfd
noncomputable def c3680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3680t⟩
theorem c3680t_closed : every (GhostNGram.checkLocal c3680M c3680S 1) c3680t.values = true := by
  decide +kernel
noncomputable def c3680 : VerifiedNonhalting4 := ⟨c3680M,
  GhostNGram.check_neverHalts c3680M c3680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3680t_closed)⟩
noncomputable def c3681M : Machine 4 := unpackMachine4 14140476677
noncomputable def c3681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcffefffbcfef0f8cfe0ffbc320fc4cfd3ff003030f0cfc03c43f2
noncomputable def c3681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3681t⟩
theorem c3681t_closed : every (GhostNGram.checkLocal c3681M c3681S 1) c3681t.values = true := by
  decide +kernel
noncomputable def c3681 : VerifiedNonhalting4 := ⟨c3681M,
  GhostNGram.check_neverHalts c3681M c3681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3681t_closed)⟩
noncomputable def c3682M : Machine 4 := unpackMachine4 14143676677
noncomputable def c3682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc32f0fbcff33f7cfc03c7c3c00c0c3c33f3cfd
noncomputable def c3682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3682t⟩
theorem c3682t_closed : every (GhostNGram.checkLocal c3682M c3682S 1) c3682t.values = true := by
  decide +kernel
noncomputable def c3682 : VerifiedNonhalting4 := ⟨c3682M,
  GhostNGram.check_neverHalts c3682M c3682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3682t_closed)⟩
noncomputable def c3683M : Machine 4 := unpackMachine4 15362876677
noncomputable def c3683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0c83ff03c403030f0cfd
noncomputable def c3683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3683t⟩
theorem c3683t_closed : every (GhostNGram.checkLocal c3683M c3683S 1) c3683t.values = true := by
  decide +kernel
noncomputable def c3683 : VerifiedNonhalting4 := ⟨c3683M,
  GhostNGram.check_neverHalts c3683M c3683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3683t_closed)⟩
noncomputable def c3684M : Machine 4 := unpackMachine4 16652476677
noncomputable def c3684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfffc32c038ccec3c4cfd00c0c3c03c4032
noncomputable def c3684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3684t⟩
theorem c3684t_closed : every (GhostNGram.checkLocal c3684M c3684S 1) c3684t.values = true := by
  decide +kernel
noncomputable def c3684 : VerifiedNonhalting4 := ⟨c3684M,
  GhostNGram.check_neverHalts c3684M c3684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3684t_closed)⟩
noncomputable def c3685M : Machine 4 := unpackMachine4 16668476677
noncomputable def c3685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3338fceffcbf32f3c830e00c8cfd3ff4f3c00c0c3c03c7c32
noncomputable def c3685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3685t⟩
theorem c3685t_closed : every (GhostNGram.checkLocal c3685M c3685S 1) c3685t.values = true := by
  decide +kernel
noncomputable def c3685 : VerifiedNonhalting4 := ⟨c3685M,
  GhostNGram.check_neverHalts c3685M c3685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3685t_closed)⟩
noncomputable def c3686M : Machine 4 := unpackMachine4 16678076677
noncomputable def c3686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33fbcfe0ffccfdf3f7c3c00c0c3c03c7c32
noncomputable def c3686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3686t⟩
theorem c3686t_closed : every (GhostNGram.checkLocal c3686M c3686S 1) c3686t.values = true := by
  decide +kernel
noncomputable def c3686 : VerifiedNonhalting4 := ⟨c3686M,
  GhostNGram.check_neverHalts c3686M c3686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3686t_closed)⟩
noncomputable def c3687M : Machine 4 := unpackMachine4 16681276677
noncomputable def c3687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c3100c3c3030f00f1
noncomputable def c3687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0f8cfef3fbcff
noncomputable def c3687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3687tl c3687tr
noncomputable def c3687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3687t⟩
theorem c3687tl_closed : every (GhostNGram.checkLocal c3687M c3687S 1) c3687tl.values = true := by
  decide +kernel
theorem c3687tr_closed : every (GhostNGram.checkLocal c3687M c3687S 1) c3687tr.values = true := by
  decide +kernel
theorem c3687t_closed : every (GhostNGram.checkLocal c3687M c3687S 1) c3687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3687tl c3687tr (by decide +kernel) c3687tl_closed c3687tr_closed
noncomputable def c3687 : VerifiedNonhalting4 := ⟨c3687M,
  GhostNGram.check_neverHalts c3687M c3687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3687t_closed)⟩
noncomputable def c3688M : Machine 4 := unpackMachine4 16684476677
noncomputable def c3688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33fbcfe0fffcfdf0c80f100c0c3c33f7c3e
noncomputable def c3688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3688t⟩
theorem c3688t_closed : every (GhostNGram.checkLocal c3688M c3688S 1) c3688t.values = true := by
  decide +kernel
noncomputable def c3688 : VerifiedNonhalting4 := ⟨c3688M,
  GhostNGram.check_neverHalts c3688M c3688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3688t_closed)⟩
noncomputable def c3689M : Machine 4 := unpackMachine4 16687676677
noncomputable def c3689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fbc3f0fffcfdf0c80f100c0c3c33f4cfe
noncomputable def c3689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3689t⟩
theorem c3689t_closed : every (GhostNGram.checkLocal c3689M c3689S 1) c3689t.values = true := by
  decide +kernel
noncomputable def c3689 : VerifiedNonhalting4 := ⟨c3689M,
  GhostNGram.check_neverHalts c3689M c3689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3689t_closed)⟩
noncomputable def c3690M : Machine 4 := unpackMachine4 16694076677
noncomputable def c3690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3233f80f100c0c3c0ff0cfd
noncomputable def c3690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3690t⟩
theorem c3690t_closed : every (GhostNGram.checkLocal c3690M c3690S 1) c3690t.values = true := by
  decide +kernel
noncomputable def c3690 : VerifiedNonhalting4 := ⟨c3690M,
  GhostNGram.check_neverHalts c3690M c3690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3690t_closed)⟩
noncomputable def c3691M : Machine 4 := unpackMachine4 16700476677
noncomputable def c3691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcffefffbcfef0f8cfe0ffbc320fc4cfd3ff003030f0cfc03c43f2
noncomputable def c3691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3691t⟩
theorem c3691t_closed : every (GhostNGram.checkLocal c3691M c3691S 1) c3691t.values = true := by
  decide +kernel
noncomputable def c3691 : VerifiedNonhalting4 := ⟨c3691M,
  GhostNGram.check_neverHalts c3691M c3691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3691t_closed)⟩
noncomputable def c3692M : Machine 4 := unpackMachine4 16703676677
noncomputable def c3692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3fff0c8cfe03c403030f0cfd
noncomputable def c3692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3692t⟩
theorem c3692t_closed : every (GhostNGram.checkLocal c3692M c3692S 1) c3692t.values = true := by
  decide +kernel
noncomputable def c3692 : VerifiedNonhalting4 := ⟨c3692M,
  GhostNGram.check_neverHalts c3692M c3692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3692t_closed)⟩
noncomputable def c3693M : Machine 4 := unpackMachine4 17986876677
noncomputable def c3693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4cf1f3c7c3c00c303030f00f1
noncomputable def c3693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cbc03f0ffcff
noncomputable def c3693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3693tl c3693tr
noncomputable def c3693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3693t⟩
theorem c3693tl_closed : every (GhostNGram.checkLocal c3693M c3693S 1) c3693tl.values = true := by
  decide +kernel
theorem c3693tr_closed : every (GhostNGram.checkLocal c3693M c3693S 1) c3693tr.values = true := by
  decide +kernel
theorem c3693t_closed : every (GhostNGram.checkLocal c3693M c3693S 1) c3693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3693tl c3693tr (by decide +kernel) c3693tl_closed c3693tr_closed
noncomputable def c3693 : VerifiedNonhalting4 := ⟨c3693M,
  GhostNGram.check_neverHalts c3693M c3693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3693t_closed)⟩
noncomputable def c3694M : Machine 4 := unpackMachine4 18050876677
noncomputable def c3694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdf0c80fdc3f4cfdc0c40f100c0c3030f30f1
noncomputable def c3694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffff0fc3f0f0f3c33f0ccff
noncomputable def c3694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c3694tl c3694tr
noncomputable def c3694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3694t⟩
theorem c3694tl_closed : every (GhostNGram.checkLocal c3694M c3694S 1) c3694tl.values = true := by
  decide +kernel
theorem c3694tr_closed : every (GhostNGram.checkLocal c3694M c3694S 1) c3694tr.values = true := by
  decide +kernel
theorem c3694t_closed : every (GhostNGram.checkLocal c3694M c3694S 1) c3694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c3694tl c3694tr (by decide +kernel) c3694tl_closed c3694tr_closed
noncomputable def c3694 : VerifiedNonhalting4 := ⟨c3694M,
  GhostNGram.check_neverHalts c3694M c3694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3694t_closed)⟩
noncomputable def c3695M : Machine 4 := unpackMachine4 18114876677
noncomputable def c3695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7cf133f40f100c0c3cf0f0cf1
noncomputable def c3695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cbc03f0ffcff
noncomputable def c3695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3695tl c3695tr
noncomputable def c3695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3695t⟩
theorem c3695tl_closed : every (GhostNGram.checkLocal c3695M c3695S 1) c3695tl.values = true := by
  decide +kernel
theorem c3695tr_closed : every (GhostNGram.checkLocal c3695M c3695S 1) c3695tr.values = true := by
  decide +kernel
theorem c3695t_closed : every (GhostNGram.checkLocal c3695M c3695S 1) c3695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3695tl c3695tr (by decide +kernel) c3695tl_closed c3695tr_closed
noncomputable def c3695 : VerifiedNonhalting4 := ⟨c3695M,
  GhostNGram.check_neverHalts c3695M c3695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3695t_closed)⟩
noncomputable def c3696M : Machine 4 := unpackMachine4 18306876677
noncomputable def c3696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff0c8cfdf3f7c3c00c0c3c03c7c03
noncomputable def c3696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3696t⟩
theorem c3696t_closed : every (GhostNGram.checkLocal c3696M c3696S 1) c3696t.values = true := by
  decide +kernel
noncomputable def c3696 : VerifiedNonhalting4 := ⟨c3696M,
  GhostNGram.check_neverHalts c3696M c3696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3696t_closed)⟩
noncomputable def c3697M : Machine 4 := unpackMachine4 18626876677
noncomputable def c3697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff0c8cfdf3f4c3c00c3c3003c7c33
noncomputable def c3697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3697t⟩
theorem c3697t_closed : every (GhostNGram.checkLocal c3697M c3697S 1) c3697t.values = true := by
  decide +kernel
noncomputable def c3697 : VerifiedNonhalting4 := ⟨c3697M,
  GhostNGram.check_neverHalts c3697M c3697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3697t_closed)⟩
noncomputable def c3698M : Machine 4 := unpackMachine4 18690876677
noncomputable def c3698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff3f40f133f4c3c00c3c30f0c7c32
noncomputable def c3698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3698t⟩
theorem c3698t_closed : every (GhostNGram.checkLocal c3698M c3698S 1) c3698t.values = true := by
  decide +kernel
noncomputable def c3698 : VerifiedNonhalting4 := ⟨c3698M,
  GhostNGram.check_neverHalts c3698M c3698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3698t_closed)⟩
noncomputable def c3699M : Machine 4 := unpackMachine4 18754876677
noncomputable def c3699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffcfdf0c80f100c0c3c33f7c33
noncomputable def c3699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3699t⟩
theorem c3699t_closed : every (GhostNGram.checkLocal c3699M c3699S 1) c3699t.values = true := by
  decide +kernel
noncomputable def c3699 : VerifiedNonhalting4 := ⟨c3699M,
  GhostNGram.check_neverHalts c3699M c3699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3699t_closed)⟩
noncomputable def c3700M : Machine 4 := unpackMachine4 19010876677
noncomputable def c3700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffcfdf0c80f100c0c3c33f7c33
noncomputable def c3700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3700t⟩
theorem c3700t_closed : every (GhostNGram.checkLocal c3700M c3700S 1) c3700t.values = true := by
  decide +kernel
noncomputable def c3700 : VerifiedNonhalting4 := ⟨c3700M,
  GhostNGram.check_neverHalts c3700M c3700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3700t_closed)⟩
noncomputable def c3701M : Machine 4 := unpackMachine4 20486076677
noncomputable def c3701tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x35e3281000a001da96cbb1daf5c4b2ec001e2d0a9b1daf5c40000000ca06d1a800048c000a76bd2300001daf18000000000602d190000180000a0001230a9b00078b4
noncomputable def c3701tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4da203b5f5d76880ed7d74d9603b6cf976580edb3e000003b5e5d368800091e5da2000247805480003824da2000eb257688003ac98d520000e0805480edb3e
noncomputable def c3701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3099490023077) c3701tl c3701tr
noncomputable def c3701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b5e03b40038000), (unpackWindows 10 3 5 0x2cbb1536b46abb45368aecb4d9602a40028000), c3701t⟩
theorem c3701tl_closed : every (GhostNGram.checkLocal c3701M c3701S 2) c3701tl.values = true := by
  decide +kernel
theorem c3701tr_closed : every (GhostNGram.checkLocal c3701M c3701S 2) c3701tr.values = true := by
  decide +kernel
theorem c3701t_closed : every (GhostNGram.checkLocal c3701M c3701S 2) c3701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3099490023077) c3701tl c3701tr (by decide +kernel) c3701tl_closed c3701tr_closed
noncomputable def c3701 : VerifiedNonhalting4 := ⟨c3701M,
  GhostNGram.check_neverHalts c3701M c3701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3701t_closed)⟩
noncomputable def c3702M : Machine 4 := unpackMachine4 20492476677
noncomputable def c3702tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x280075a5c3ae001d71400000032812a6e75b5352e9b9d6d4d40000b68ca070eb800089c2a7075b6ae0002800048c000000006000001d6d180000a75b5232e9c1d6dab8
noncomputable def c3702tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ada5d38700eb6dfba70001dcb805480ebc364dd203af0db0e900003824e1c000247805480003820152b6d6f85374adb5be175e20000e08a9c000772e
noncomputable def c3702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1341908876233) c3702tl c3702tr
noncomputable def c3702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3ada03ac0038000), (unpackWindows 10 3 5 0x2e9c1538c3af74dca9ba70e4dd202a40028000), c3702t⟩
theorem c3702tl_closed : every (GhostNGram.checkLocal c3702M c3702S 2) c3702tl.values = true := by
  decide +kernel
theorem c3702tr_closed : every (GhostNGram.checkLocal c3702M c3702S 2) c3702tr.values = true := by
  decide +kernel
theorem c3702t_closed : every (GhostNGram.checkLocal c3702M c3702S 2) c3702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1341908876233) c3702tl c3702tr (by decide +kernel) c3702tl_closed c3702tr_closed
noncomputable def c3702 : VerifiedNonhalting4 := ⟨c3702M,
  GhostNGram.check_neverHalts c3702M c3702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3702t_closed)⟩
noncomputable def c3703M : Machine 4 := unpackMachine4 20495676677
noncomputable def c3703tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff10c3f433fc0fff000f103fc0fff0000c0f0f03cfc0303c
noncomputable def c3703tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffff3fffc0ff00fffc3ff3cf38ffce0fff4f0323c33bc03f
noncomputable def c3703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c3703tl c3703tr
noncomputable def c3703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3703t⟩
theorem c3703tl_closed : every (GhostNGram.checkLocal c3703M c3703S 2) c3703tl.values = true := by
  decide +kernel
theorem c3703tr_closed : every (GhostNGram.checkLocal c3703M c3703S 2) c3703tr.values = true := by
  decide +kernel
theorem c3703t_closed : every (GhostNGram.checkLocal c3703M c3703S 2) c3703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c3703tl c3703tr (by decide +kernel) c3703tl_closed c3703tr_closed
noncomputable def c3703 : VerifiedNonhalting4 := ⟨c3703M,
  GhostNGram.check_neverHalts c3703M c3703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3703t_closed)⟩
noncomputable def c3704M : Machine 4 := unpackMachine4 20502076677
noncomputable def c3704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4ffc03c4f3c00c03f030f0cfc
noncomputable def c3704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffcceff3bff23ff7c32f3cbc0e
noncomputable def c3704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3704tl c3704tr
noncomputable def c3704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3704t⟩
theorem c3704tl_closed : every (GhostNGram.checkLocal c3704M c3704S 1) c3704tl.values = true := by
  decide +kernel
theorem c3704tr_closed : every (GhostNGram.checkLocal c3704M c3704S 1) c3704tr.values = true := by
  decide +kernel
theorem c3704t_closed : every (GhostNGram.checkLocal c3704M c3704S 1) c3704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3704tl c3704tr (by decide +kernel) c3704tl_closed c3704tr_closed
noncomputable def c3704 : VerifiedNonhalting4 := ⟨c3704M,
  GhostNGram.check_neverHalts c3704M c3704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3704t_closed)⟩
noncomputable def c3705M : Machine 4 := unpackMachine4 20505276677
noncomputable def c3705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3d33f40f10fc4c3d3cf0cfc00c03f030f0ffc
noncomputable def c3705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcceff380ffffcbc0ef0cbf32f3cbf0e
noncomputable def c3705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3705tl c3705tr
noncomputable def c3705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3705t⟩
theorem c3705tl_closed : every (GhostNGram.checkLocal c3705M c3705S 1) c3705tl.values = true := by
  decide +kernel
theorem c3705tr_closed : every (GhostNGram.checkLocal c3705M c3705S 1) c3705tr.values = true := by
  decide +kernel
theorem c3705t_closed : every (GhostNGram.checkLocal c3705M c3705S 1) c3705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3705tl c3705tr (by decide +kernel) c3705tl_closed c3705tr_closed
noncomputable def c3705 : VerifiedNonhalting4 := ⟨c3705M,
  GhostNGram.check_neverHalts c3705M c3705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3705t_closed)⟩
noncomputable def c3706M : Machine 4 := unpackMachine4 20508476677
noncomputable def c3706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffd00c80f10fc4cfd3cf0cfc00c03f030f0ffc
noncomputable def c3706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce0ffcf0efc3bcce0038c0efccbcf2ffcbc0e
noncomputable def c3706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3706tl c3706tr
noncomputable def c3706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3706t⟩
theorem c3706tl_closed : every (GhostNGram.checkLocal c3706M c3706S 1) c3706tl.values = true := by
  decide +kernel
theorem c3706tr_closed : every (GhostNGram.checkLocal c3706M c3706S 1) c3706tr.values = true := by
  decide +kernel
theorem c3706t_closed : every (GhostNGram.checkLocal c3706M c3706S 1) c3706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3706tl c3706tr (by decide +kernel) c3706tl_closed c3706tr_closed
noncomputable def c3706 : VerifiedNonhalting4 := ⟨c3706M,
  GhostNGram.check_neverHalts c3706M c3706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3706t_closed)⟩
noncomputable def c3707M : Machine 4 := unpackMachine4 20511676677
noncomputable def c3707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdf0c83f13ff00f133f4f3c03f03f000c00f030f0cfc
noncomputable def c3707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfc3ffff3803f30fcf0efc38c0ef3cbff2f03bcce
noncomputable def c3707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3707tl c3707tr
noncomputable def c3707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3707t⟩
theorem c3707tl_closed : every (GhostNGram.checkLocal c3707M c3707S 1) c3707tl.values = true := by
  decide +kernel
theorem c3707tr_closed : every (GhostNGram.checkLocal c3707M c3707S 1) c3707tr.values = true := by
  decide +kernel
theorem c3707t_closed : every (GhostNGram.checkLocal c3707M c3707S 1) c3707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3707tl c3707tr (by decide +kernel) c3707tl_closed c3707tr_closed
noncomputable def c3707 : VerifiedNonhalting4 := ⟨c3707M,
  GhostNGram.check_neverHalts c3707M c3707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3707t_closed)⟩
noncomputable def c3708M : Machine 4 := unpackMachine4 20518076677
noncomputable def c3708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffc30f3c3c00c3c300fc0cfc
noncomputable def c3708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83fff0f8cfe33f7cfdf0cbcfe
noncomputable def c3708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3708tl c3708tr
noncomputable def c3708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3708t⟩
theorem c3708tl_closed : every (GhostNGram.checkLocal c3708M c3708S 1) c3708tl.values = true := by
  decide +kernel
theorem c3708tr_closed : every (GhostNGram.checkLocal c3708M c3708S 1) c3708tr.values = true := by
  decide +kernel
theorem c3708t_closed : every (GhostNGram.checkLocal c3708M c3708S 1) c3708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3708tl c3708tr (by decide +kernel) c3708tl_closed c3708tr_closed
noncomputable def c3708 : VerifiedNonhalting4 := ⟨c3708M,
  GhostNGram.check_neverHalts c3708M c3708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3708t_closed)⟩
noncomputable def c3709M : Machine 4 := unpackMachine4 20521276677
noncomputable def c3709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d33f40f1fff3c310fc4cfc0ff03f000c3c3030f0ffc
noncomputable def c3709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffcfe3ffbc3efff7c3233fbffe
noncomputable def c3709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3709tl c3709tr
noncomputable def c3709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3709t⟩
theorem c3709tl_closed : every (GhostNGram.checkLocal c3709M c3709S 1) c3709tl.values = true := by
  decide +kernel
theorem c3709tr_closed : every (GhostNGram.checkLocal c3709M c3709S 1) c3709tr.values = true := by
  decide +kernel
theorem c3709t_closed : every (GhostNGram.checkLocal c3709M c3709S 1) c3709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3709tl c3709tr (by decide +kernel) c3709tl_closed c3709tr_closed
noncomputable def c3709 : VerifiedNonhalting4 := ⟨c3709M,
  GhostNGram.check_neverHalts c3709M c3709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3709t_closed)⟩
noncomputable def c3710M : Machine 4 := unpackMachine4 20524476677
noncomputable def c3710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ffc03c43f133f03fc00c03f030f0ffc
noncomputable def c3710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3fffcfef0cbc3e33f8ffe
noncomputable def c3710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3710tl c3710tr
noncomputable def c3710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3710t⟩
theorem c3710tl_closed : every (GhostNGram.checkLocal c3710M c3710S 1) c3710tl.values = true := by
  decide +kernel
theorem c3710tr_closed : every (GhostNGram.checkLocal c3710M c3710S 1) c3710tr.values = true := by
  decide +kernel
theorem c3710t_closed : every (GhostNGram.checkLocal c3710M c3710S 1) c3710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3710tl c3710tr (by decide +kernel) c3710tl_closed c3710tr_closed
noncomputable def c3710 : VerifiedNonhalting4 := ⟨c3710M,
  GhostNGram.check_neverHalts c3710M c3710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3710t_closed)⟩
noncomputable def c3711M : Machine 4 := unpackMachine4 20534076677
noncomputable def c3711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fffc3e33f7c32f3f8ffc03c4c3c00c03f033f03f1
noncomputable def c3711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3711t⟩
theorem c3711t_closed : every (GhostNGram.checkLocal c3711M c3711S 1) c3711t.values = true := by
  decide +kernel
noncomputable def c3711 : VerifiedNonhalting4 := ⟨c3711M,
  GhostNGram.check_neverHalts c3711M c3711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3711t_closed)⟩
noncomputable def c3712M : Machine 4 := unpackMachine4 20537276677
noncomputable def c3712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83fff0f8ffdf0cbcfe0fc4ffc03c4c3c00c03f033f0cfd
noncomputable def c3712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3712t⟩
theorem c3712t_closed : every (GhostNGram.checkLocal c3712M c3712S 1) c3712t.values = true := by
  decide +kernel
noncomputable def c3712 : VerifiedNonhalting4 := ⟨c3712M,
  GhostNGram.check_neverHalts c3712M c3712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3712t_closed)⟩
noncomputable def c3713M : Machine 4 := unpackMachine4 20540476677
noncomputable def c3713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f10fc4cfc00c03f030f0ffc
noncomputable def c3713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffefffbcfe0fcbc3e33f83fe
noncomputable def c3713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3713tl c3713tr
noncomputable def c3713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3713t⟩
theorem c3713tl_closed : every (GhostNGram.checkLocal c3713M c3713S 1) c3713tl.values = true := by
  decide +kernel
theorem c3713tr_closed : every (GhostNGram.checkLocal c3713M c3713S 1) c3713tr.values = true := by
  decide +kernel
theorem c3713t_closed : every (GhostNGram.checkLocal c3713M c3713S 1) c3713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3713tl c3713tr (by decide +kernel) c3713tl_closed c3713tr_closed
noncomputable def c3713 : VerifiedNonhalting4 := ⟨c3713M,
  GhostNGram.check_neverHalts c3713M c3713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3713t_closed)⟩
noncomputable def c3714M : Machine 4 := unpackMachine4 20543676677
noncomputable def c3714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff00f10fc4cfc00c03f030f03fc
noncomputable def c3714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcffef0f8cfef3fbffe
noncomputable def c3714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3714tl c3714tr
noncomputable def c3714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3714t⟩
theorem c3714tl_closed : every (GhostNGram.checkLocal c3714M c3714S 1) c3714tl.values = true := by
  decide +kernel
theorem c3714tr_closed : every (GhostNGram.checkLocal c3714M c3714S 1) c3714tr.values = true := by
  decide +kernel
theorem c3714t_closed : every (GhostNGram.checkLocal c3714M c3714S 1) c3714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3714tl c3714tr (by decide +kernel) c3714tl_closed c3714tr_closed
noncomputable def c3714 : VerifiedNonhalting4 := ⟨c3714M,
  GhostNGram.check_neverHalts c3714M c3714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3714t_closed)⟩
noncomputable def c3715M : Machine 4 := unpackMachine4 21772476677
noncomputable def c3715tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff1003c7c0f103fc433fc000c0303ccc0f3f3fc
noncomputable def c3715tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3ff3c33bf0ce00ffcf0320c3f730fdc00cbc00e
noncomputable def c3715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3715tl c3715tr
noncomputable def c3715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c3715t⟩
theorem c3715tl_closed : every (GhostNGram.checkLocal c3715M c3715S 2) c3715tl.values = true := by
  decide +kernel
theorem c3715tr_closed : every (GhostNGram.checkLocal c3715M c3715S 2) c3715tr.values = true := by
  decide +kernel
theorem c3715t_closed : every (GhostNGram.checkLocal c3715M c3715S 2) c3715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3715tl c3715tr (by decide +kernel) c3715tl_closed c3715tr_closed
noncomputable def c3715 : VerifiedNonhalting4 := ⟨c3715M,
  GhostNGram.check_neverHalts c3715M c3715S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3715t_closed)⟩
noncomputable def c3716M : Machine 4 := unpackMachine4 21775676677
noncomputable def c3716tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca040001d6d2819d6603aeb70b59adabadc9d66b6aeb70b598000ac49d660002b1000280ebab400000000600002800048c000ab6aead0b5980ebadc
noncomputable def c3716tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x29d6d5d52d6675b5756b3ab5779b92d66001d75675980075d5016a75de6e6b3a9d779b9000a001d69405a80119b9acea00466e405ab5779b9
noncomputable def c3716tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56021633) c3716tll c3716tlr
noncomputable def c3716trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5ab56d72eacead5b5cbab3a800772e016a75b5cbab3a9d6d72e01520000e0ab3a8000382000ad5b5754b59b56d5d59d66d5b575405a800772e
noncomputable def c3716trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5aadab6cfaceab6adb3e7572dabbb7016a03adb3eb3a80eb6cf2d5c03aeede75700ebbb70000b6ada5cb57000089f9d5c000227cb572dabbb7
noncomputable def c3716tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 964247) c3716trl c3716trr
noncomputable def c3716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2704115422677) c3716tl c3716tr
noncomputable def c3716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1ab69d6d5b5603ac0038000), (unpackWindows 6 3 5 0x2b3a80b59d665acc0028000), c3716t⟩
theorem c3716tll_closed : every (GhostNGram.checkLocal c3716M c3716S 2) c3716tll.values = true := by
  decide +kernel
theorem c3716tlr_closed : every (GhostNGram.checkLocal c3716M c3716S 2) c3716tlr.values = true := by
  decide +kernel
theorem c3716tl_closed : every (GhostNGram.checkLocal c3716M c3716S 2) c3716tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56021633) c3716tll c3716tlr (by decide +kernel) c3716tll_closed c3716tlr_closed
theorem c3716trl_closed : every (GhostNGram.checkLocal c3716M c3716S 2) c3716trl.values = true := by
  decide +kernel
theorem c3716trr_closed : every (GhostNGram.checkLocal c3716M c3716S 2) c3716trr.values = true := by
  decide +kernel
theorem c3716tr_closed : every (GhostNGram.checkLocal c3716M c3716S 2) c3716tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 964247) c3716trl c3716trr (by decide +kernel) c3716trl_closed c3716trr_closed
theorem c3716t_closed : every (GhostNGram.checkLocal c3716M c3716S 2) c3716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2704115422677) c3716tl c3716tr (by decide +kernel) c3716tl_closed c3716tr_closed
noncomputable def c3716 : VerifiedNonhalting4 := ⟨c3716M,
  GhostNGram.check_neverHalts c3716M c3716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3716t_closed)⟩
noncomputable def c3717M : Machine 4 := unpackMachine4 21782076677
noncomputable def c3717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffcceff3bff2f0cbcf2f038cfd03c43f133f003030f0f3c3ff0ffd
noncomputable def c3717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3717t⟩
theorem c3717t_closed : every (GhostNGram.checkLocal c3717M c3717S 1) c3717t.values = true := by
  decide +kernel
noncomputable def c3717 : VerifiedNonhalting4 := ⟨c3717M,
  GhostNGram.check_neverHalts c3717M c3717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3717t_closed)⟩
noncomputable def c3718M : Machine 4 := unpackMachine4 21785276677
noncomputable def c3718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f43f130f4f3d33f0ffc00c0c3c3cf00f1
noncomputable def c3718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcceff380ffffcbc0ef0cbf32f3cbf0e
noncomputable def c3718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3718tl c3718tr
noncomputable def c3718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3718t⟩
theorem c3718tl_closed : every (GhostNGram.checkLocal c3718M c3718S 1) c3718tl.values = true := by
  decide +kernel
theorem c3718tr_closed : every (GhostNGram.checkLocal c3718M c3718S 1) c3718tr.values = true := by
  decide +kernel
theorem c3718t_closed : every (GhostNGram.checkLocal c3718M c3718S 1) c3718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3718tl c3718tr (by decide +kernel) c3718tl_closed c3718tr_closed
noncomputable def c3718 : VerifiedNonhalting4 := ⟨c3718M,
  GhostNGram.check_neverHalts c3718M c3718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3718t_closed)⟩
noncomputable def c3719M : Machine 4 := unpackMachine4 21788476677
noncomputable def c3719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32f0c83f133f4ffd33f0ffc00c0c3c3cf00f1
noncomputable def c3719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffff0ef33bfce303bc0ef3cbff20038f0e
noncomputable def c3719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3719tl c3719tr
noncomputable def c3719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3719t⟩
theorem c3719tl_closed : every (GhostNGram.checkLocal c3719M c3719S 1) c3719tl.values = true := by
  decide +kernel
theorem c3719tr_closed : every (GhostNGram.checkLocal c3719M c3719S 1) c3719tr.values = true := by
  decide +kernel
theorem c3719t_closed : every (GhostNGram.checkLocal c3719M c3719S 1) c3719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3719tl c3719tr (by decide +kernel) c3719tl_closed c3719tr_closed
noncomputable def c3719 : VerifiedNonhalting4 := ⟨c3719M,
  GhostNGram.check_neverHalts c3719M c3719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3719t_closed)⟩
noncomputable def c3720M : Machine 4 := unpackMachine4 21798076677
noncomputable def c3720tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb57ae6bacc000ab9aead0b5780ebacc7d5e03aeb31f57800089c00000000600002800048c2d5e000227000280ebab4
noncomputable def c3720tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d5e75cd755f5780075c5000a75cd75400280075a50000000ca040001d6d281000135b4a04b5780075c5
noncomputable def c3720tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2153840556748) c3720tll c3720tlr
noncomputable def c3720trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16a75cdeb805a80077aeabea001deb80548000382000b35cd754b57cd735d57d5f35cd756af88000382
noncomputable def c3720trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xabeab9ae6feafa80eb9bf016ab9ae6fc0002e6b697016b35cdebaafacd737ae000003ada5c05a80eb9bf
noncomputable def c3720tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2953491986350) c3720trl c3720trr
noncomputable def c3720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2153822762453) c3720tl c3720tr
noncomputable def c3720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26b99d735cd603ac0038000), (unpackWindows 6 3 5 0x2afa80b57d5e5abc0028000), c3720t⟩
theorem c3720tll_closed : every (GhostNGram.checkLocal c3720M c3720S 2) c3720tll.values = true := by
  decide +kernel
theorem c3720tlr_closed : every (GhostNGram.checkLocal c3720M c3720S 2) c3720tlr.values = true := by
  decide +kernel
theorem c3720tl_closed : every (GhostNGram.checkLocal c3720M c3720S 2) c3720tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2153840556748) c3720tll c3720tlr (by decide +kernel) c3720tll_closed c3720tlr_closed
theorem c3720trl_closed : every (GhostNGram.checkLocal c3720M c3720S 2) c3720trl.values = true := by
  decide +kernel
theorem c3720trr_closed : every (GhostNGram.checkLocal c3720M c3720S 2) c3720trr.values = true := by
  decide +kernel
theorem c3720tr_closed : every (GhostNGram.checkLocal c3720M c3720S 2) c3720tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2953491986350) c3720trl c3720trr (by decide +kernel) c3720trl_closed c3720trr_closed
theorem c3720t_closed : every (GhostNGram.checkLocal c3720M c3720S 2) c3720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2153822762453) c3720tl c3720tr (by decide +kernel) c3720tl_closed c3720tr_closed
noncomputable def c3720 : VerifiedNonhalting4 := ⟨c3720M,
  GhostNGram.check_neverHalts c3720M c3720S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3720t_closed)⟩
noncomputable def c3721M : Machine 4 := unpackMachine4 21801276677
noncomputable def c3721tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fdfcff7f03d0c3f7f0fd0fff000f1000c0303c0cff00ff1
noncomputable def c3721tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc03ff3cffc0fff3cff8fffeffff4f0323c3f8f0ff
noncomputable def c3721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c3721tl c3721tr
noncomputable def c3721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3721t⟩
theorem c3721tl_closed : every (GhostNGram.checkLocal c3721M c3721S 2) c3721tl.values = true := by
  decide +kernel
theorem c3721tr_closed : every (GhostNGram.checkLocal c3721M c3721S 2) c3721tr.values = true := by
  decide +kernel
theorem c3721t_closed : every (GhostNGram.checkLocal c3721M c3721S 2) c3721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c3721tl c3721tr (by decide +kernel) c3721tl_closed c3721tr_closed
noncomputable def c3721 : VerifiedNonhalting4 := ⟨c3721M,
  GhostNGram.check_neverHalts c3721M c3721S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3721t_closed)⟩
noncomputable def c3722M : Machine 4 := unpackMachine4 21804476677
noncomputable def c3722tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7e5e001e714000556d281000a001d694b7780079c5000b3aaeed0000000328100000000600002800048c000a03aeed00001d6d281
noncomputable def c3722tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7e5e000227aef88000382cbe20000e08b77800089e2ddf59d6795f97d6759e5000b59d5774b779e759e57e5e79d67940548000382
noncomputable def c3722tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 703026653) c3722tll c3722tlr
noncomputable def c3722trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7e5e03cf35aefcd6757cecbf359d5f38b7780f3cd6cbf2001df3aefc9e757ce016e79d5eb805bd6757aebbf2001df3b2fc9e757ce
noncomputable def c3722trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32fcceb3abfcbf203ceafc05bceb3abfbbf33aceafc05b80f3abf7e5f3acf35800000eb69700013aada5eefc80f3abf
noncomputable def c3722tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 788074806486) c3722trl c3722trr
noncomputable def c3722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24561874862) c3722tl c3722tr
noncomputable def c3722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xacea79d675980f39d5603ac0038000), (unpackWindows 7 3 5 0x197e6efc80b77e5e5bbc0028000), c3722t⟩
theorem c3722tll_closed : every (GhostNGram.checkLocal c3722M c3722S 2) c3722tll.values = true := by
  decide +kernel
theorem c3722tlr_closed : every (GhostNGram.checkLocal c3722M c3722S 2) c3722tlr.values = true := by
  decide +kernel
theorem c3722tl_closed : every (GhostNGram.checkLocal c3722M c3722S 2) c3722tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 703026653) c3722tll c3722tlr (by decide +kernel) c3722tll_closed c3722tlr_closed
theorem c3722trl_closed : every (GhostNGram.checkLocal c3722M c3722S 2) c3722trl.values = true := by
  decide +kernel
theorem c3722trr_closed : every (GhostNGram.checkLocal c3722M c3722S 2) c3722trr.values = true := by
  decide +kernel
theorem c3722tr_closed : every (GhostNGram.checkLocal c3722M c3722S 2) c3722tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 788074806486) c3722trl c3722trr (by decide +kernel) c3722trl_closed c3722trr_closed
theorem c3722t_closed : every (GhostNGram.checkLocal c3722M c3722S 2) c3722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24561874862) c3722tl c3722tr (by decide +kernel) c3722tl_closed c3722tr_closed
noncomputable def c3722 : VerifiedNonhalting4 := ⟨c3722M,
  GhostNGram.check_neverHalts c3722M c3722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3722t_closed)⟩
noncomputable def c3723M : Machine 4 := unpackMachine4 21814076677
noncomputable def c3723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83fff0cbc3ef3f80f10fc4cfc00c0c3c3ff0cfd
noncomputable def c3723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3723t⟩
theorem c3723t_closed : every (GhostNGram.checkLocal c3723M c3723S 1) c3723t.values = true := by
  decide +kernel
noncomputable def c3723 : VerifiedNonhalting4 := ⟨c3723M,
  GhostNGram.check_neverHalts c3723M c3723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3723t_closed)⟩
noncomputable def c3724M : Machine 4 := unpackMachine4 21817276677
noncomputable def c3724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fffc3e3ff7c32f3f80f10fc4cfc00c0c3c3ff0cfd
noncomputable def c3724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3724t⟩
theorem c3724t_closed : every (GhostNGram.checkLocal c3724M c3724S 1) c3724t.values = true := by
  decide +kernel
noncomputable def c3724 : VerifiedNonhalting4 := ⟨c3724M,
  GhostNGram.check_neverHalts c3724M c3724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3724t_closed)⟩
noncomputable def c3725M : Machine 4 := unpackMachine4 21820476677
noncomputable def c3725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcffefffbcfef0f8cfe0ffbc320fc4cfd3ff003030f0cfc03c43f2
noncomputable def c3725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3725t⟩
theorem c3725t_closed : every (GhostNGram.checkLocal c3725M c3725S 1) c3725t.values = true := by
  decide +kernel
noncomputable def c3725 : VerifiedNonhalting4 := ⟨c3725M,
  GhostNGram.check_neverHalts c3725M c3725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3725t_closed)⟩
noncomputable def c3726M : Machine 4 := unpackMachine4 23052476677
noncomputable def c3726tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x58adb7ae18d62b6deb870ea80075c50000b69ca0400280075a58e1c001eb24b1a9d6d8dcac6a75b63730ea800089c00000000600002800048c000a75b62700000003281
noncomputable def c3726tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ada5e38700eb6d78d6203af0d8b1c1d6dbbaac7075b6ee8b1c000772eac70001dcb80001d6d38275620000e0b0e900003828e1c000247805880ebc36
noncomputable def c3726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796930) c3726tl c3726tr
noncomputable def c3726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3ada03ac0038000), (unpackWindows 10 3 5 0x2b1c1638ac6a58d70eac6b101631c380028000), c3726t⟩
theorem c3726tl_closed : every (GhostNGram.checkLocal c3726M c3726S 2) c3726tl.values = true := by
  decide +kernel
theorem c3726tr_closed : every (GhostNGram.checkLocal c3726M c3726S 2) c3726tr.values = true := by
  decide +kernel
theorem c3726t_closed : every (GhostNGram.checkLocal c3726M c3726S 2) c3726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796930) c3726tl c3726tr (by decide +kernel) c3726tl_closed c3726tr_closed
noncomputable def c3726 : VerifiedNonhalting4 := ⟨c3726M,
  GhostNGram.check_neverHalts c3726M c3726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3726t_closed)⟩
noncomputable def c3727M : Machine 4 := unpackMachine4 23055676677
noncomputable def c3727tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0323c3c830fd0cff43ffd0fff000f1000c0303c0cff00ff1
noncomputable def c3727tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffff3fffc0ff00fffc3ff3cf38ffce03fc8fff23c33bc03f
noncomputable def c3727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c3727tl c3727tr
noncomputable def c3727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3727t⟩
theorem c3727tl_closed : every (GhostNGram.checkLocal c3727M c3727S 2) c3727tl.values = true := by
  decide +kernel
theorem c3727tr_closed : every (GhostNGram.checkLocal c3727M c3727S 2) c3727tr.values = true := by
  decide +kernel
theorem c3727t_closed : every (GhostNGram.checkLocal c3727M c3727S 2) c3727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c3727tl c3727tr (by decide +kernel) c3727tl_closed c3727tr_closed
noncomputable def c3727 : VerifiedNonhalting4 := ⟨c3727M,
  GhostNGram.check_neverHalts c3727M c3727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3727t_closed)⟩
noncomputable def c3728M : Machine 4 := unpackMachine4 23062076677
noncomputable def c3728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f10fc4cfc00c0c3c3cf0ffc
noncomputable def c3728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffcceff3bff2f0cbcf20fcbc0e
noncomputable def c3728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3728tl c3728tr
noncomputable def c3728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3728t⟩
theorem c3728tl_closed : every (GhostNGram.checkLocal c3728M c3728S 1) c3728tl.values = true := by
  decide +kernel
theorem c3728tr_closed : every (GhostNGram.checkLocal c3728M c3728S 1) c3728tr.values = true := by
  decide +kernel
theorem c3728t_closed : every (GhostNGram.checkLocal c3728M c3728S 1) c3728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3728tl c3728tr (by decide +kernel) c3728tl_closed c3728tr_closed
noncomputable def c3728 : VerifiedNonhalting4 := ⟨c3728M,
  GhostNGram.check_neverHalts c3728M c3728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3728t_closed)⟩
noncomputable def c3729M : Machine 4 := unpackMachine4 23065276677
noncomputable def c3729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd3ff43f130f4f3d33f0ffc00c0c3c3cf00f1
noncomputable def c3729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcceff380ffffcbc0efccbcf20fcbf0e
noncomputable def c3729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3729tl c3729tr
noncomputable def c3729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3729t⟩
theorem c3729tl_closed : every (GhostNGram.checkLocal c3729M c3729S 1) c3729tl.values = true := by
  decide +kernel
theorem c3729tr_closed : every (GhostNGram.checkLocal c3729M c3729S 1) c3729tr.values = true := by
  decide +kernel
theorem c3729t_closed : every (GhostNGram.checkLocal c3729M c3729S 1) c3729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3729tl c3729tr (by decide +kernel) c3729tl_closed c3729tr_closed
noncomputable def c3729 : VerifiedNonhalting4 := ⟨c3729M,
  GhostNGram.check_neverHalts c3729M c3729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3729t_closed)⟩
noncomputable def c3730M : Machine 4 := unpackMachine4 23068476677
noncomputable def c3730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32f0c83f133f4ffd33f0ffc00c0c3c3cf00f1
noncomputable def c3730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce0ffcf0efc3bcce0038c0ef3c83f2ffcbc0e
noncomputable def c3730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3730tl c3730tr
noncomputable def c3730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3730t⟩
theorem c3730tl_closed : every (GhostNGram.checkLocal c3730M c3730S 1) c3730tl.values = true := by
  decide +kernel
theorem c3730tr_closed : every (GhostNGram.checkLocal c3730M c3730S 1) c3730tr.values = true := by
  decide +kernel
theorem c3730t_closed : every (GhostNGram.checkLocal c3730M c3730S 1) c3730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3730tl c3730tr (by decide +kernel) c3730tl_closed c3730tr_closed
noncomputable def c3730 : VerifiedNonhalting4 := ⟨c3730M,
  GhostNGram.check_neverHalts c3730M c3730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3730t_closed)⟩
noncomputable def c3731M : Machine 4 := unpackMachine4 23078076677
noncomputable def c3731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f133f4ffcfff00f1f0f0cfc00c3c3030f3cfc
noncomputable def c3731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcffff3f83fef0c83f2f0f8ffe
noncomputable def c3731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3731tl c3731tr
noncomputable def c3731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3731t⟩
theorem c3731tl_closed : every (GhostNGram.checkLocal c3731M c3731S 1) c3731tl.values = true := by
  decide +kernel
theorem c3731tr_closed : every (GhostNGram.checkLocal c3731M c3731S 1) c3731tr.values = true := by
  decide +kernel
theorem c3731t_closed : every (GhostNGram.checkLocal c3731M c3731S 1) c3731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3731tl c3731tr (by decide +kernel) c3731tl_closed c3731tr_closed
noncomputable def c3731 : VerifiedNonhalting4 := ⟨c3731M,
  GhostNGram.check_neverHalts c3731M c3731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3731t_closed)⟩
noncomputable def c3732M : Machine 4 := unpackMachine4 23081276677
noncomputable def c3732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f4ffd0fc7c3d33f4ffcf0c4c3c00c3c3033f00f1
noncomputable def c3732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3fe3ffbc3ef0c83f2f3fbffe
noncomputable def c3732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3732tl c3732tr
noncomputable def c3732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3732t⟩
theorem c3732tl_closed : every (GhostNGram.checkLocal c3732M c3732S 1) c3732tl.values = true := by
  decide +kernel
theorem c3732tr_closed : every (GhostNGram.checkLocal c3732M c3732S 1) c3732tr.values = true := by
  decide +kernel
theorem c3732t_closed : every (GhostNGram.checkLocal c3732M c3732S 1) c3732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3732tl c3732tr (by decide +kernel) c3732tl_closed c3732tr_closed
noncomputable def c3732 : VerifiedNonhalting4 := ⟨c3732M,
  GhostNGram.check_neverHalts c3732M c3732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3732t_closed)⟩
noncomputable def c3733M : Machine 4 := unpackMachine4 23084476677
noncomputable def c3733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c320fc4cfdf3f4ffc00c0c3c33f00f1
noncomputable def c3733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3ffc3fef0f8cfef3f8ffe
noncomputable def c3733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3733tl c3733tr
noncomputable def c3733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3733t⟩
theorem c3733tl_closed : every (GhostNGram.checkLocal c3733M c3733S 1) c3733tl.values = true := by
  decide +kernel
theorem c3733tr_closed : every (GhostNGram.checkLocal c3733M c3733S 1) c3733tr.values = true := by
  decide +kernel
theorem c3733t_closed : every (GhostNGram.checkLocal c3733M c3733S 1) c3733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3733tl c3733tr (by decide +kernel) c3733tl_closed c3733tr_closed
noncomputable def c3733 : VerifiedNonhalting4 := ⟨c3733M,
  GhostNGram.check_neverHalts c3733M c3733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3733t_closed)⟩
noncomputable def c3734M : Machine 4 := unpackMachine4 23087676677
noncomputable def c3734tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c80ff10c3f43ffc000c0303c0cff000f1
noncomputable def c3734tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc03fffcffff03f3c3f8f3fe3fffbf0ff
noncomputable def c3734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c3734tl c3734tr
noncomputable def c3734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3734t⟩
theorem c3734tl_closed : every (GhostNGram.checkLocal c3734M c3734S 2) c3734tl.values = true := by
  decide +kernel
theorem c3734tr_closed : every (GhostNGram.checkLocal c3734M c3734S 2) c3734tr.values = true := by
  decide +kernel
theorem c3734t_closed : every (GhostNGram.checkLocal c3734M c3734S 2) c3734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c3734tl c3734tr (by decide +kernel) c3734tl_closed c3734tr_closed
noncomputable def c3734 : VerifiedNonhalting4 := ⟨c3734M,
  GhostNGram.check_neverHalts c3734M c3734S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3734t_closed)⟩
noncomputable def c3735M : Machine 4 := unpackMachine4 23094076677
noncomputable def c3735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fffc3ef0c83f2f3f80f10fc4cfc00c0c3c3ff0cfd
noncomputable def c3735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3735t⟩
theorem c3735t_closed : every (GhostNGram.checkLocal c3735M c3735S 1) c3735t.values = true := by
  decide +kernel
noncomputable def c3735 : VerifiedNonhalting4 := ⟨c3735M,
  GhostNGram.check_neverHalts c3735M c3735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3735t_closed)⟩
noncomputable def c3736M : Machine 4 := unpackMachine4 23097276677
noncomputable def c3736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83fff0fbc320fcbcfe33f40f10fc4cfc00c0c3c3ff0ffd
noncomputable def c3736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3736t⟩
theorem c3736t_closed : every (GhostNGram.checkLocal c3736M c3736S 1) c3736t.values = true := by
  decide +kernel
noncomputable def c3736 : VerifiedNonhalting4 := ⟨c3736M,
  GhostNGram.check_neverHalts c3736M c3736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3736t_closed)⟩
noncomputable def c3737M : Machine 4 := unpackMachine4 23100476677
noncomputable def c3737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcffefffbcfef0f8cfe0ffbc320fc4cfd3ff003030f0cfc03c43f2
noncomputable def c3737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3737t⟩
theorem c3737t_closed : every (GhostNGram.checkLocal c3737M c3737S 1) c3737t.values = true := by
  decide +kernel
noncomputable def c3737 : VerifiedNonhalting4 := ⟨c3737M,
  GhostNGram.check_neverHalts c3737M c3737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3737t_closed)⟩
noncomputable def c3738M : Machine 4 := unpackMachine4 24706876677
noncomputable def c3738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30fffcf2f0cbf32ffc80f133f4c3c00c03303cf0ffd
noncomputable def c3738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3738t⟩
theorem c3738t_closed : every (GhostNGram.checkLocal c3738M c3738S 1) c3738t.values = true := by
  decide +kernel
noncomputable def c3738 : VerifiedNonhalting4 := ⟨c3738M,
  GhostNGram.check_neverHalts c3738M c3738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3738t_closed)⟩
noncomputable def c3739M : Machine 4 := unpackMachine4 24834876677
noncomputable def c3739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30fffcf20ccbf32ffc8cfd3ff4f3c00c0c3c03c7c32
noncomputable def c3739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3739t⟩
theorem c3739t_closed : every (GhostNGram.checkLocal c3739M c3739S 1) c3739t.values = true := by
  decide +kernel
noncomputable def c3739 : VerifiedNonhalting4 := ⟨c3739M,
  GhostNGram.check_neverHalts c3739M c3739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3739t_closed)⟩
noncomputable def c3740M : Machine 4 := unpackMachine4 393316677
noncomputable def c3740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cce000fc32f3c700d33380f1c3c4c3c00c3030f0f0cf1
noncomputable def c3740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3740t⟩
theorem c3740t_closed : every (GhostNGram.checkLocal c3740M c3740S 1) c3740t.values = true := by
  decide +kernel
noncomputable def c3740 : VerifiedNonhalting4 := ⟨c3740M,
  GhostNGram.check_neverHalts c3740M c3740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3740t_closed)⟩
noncomputable def c3741M : Machine 4 := unpackMachine4 137356677
noncomputable def c3741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f303333b0cdf0c8c03c0340f1c3c4c3c00c0c30c0c40cd
noncomputable def c3741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3741t⟩
theorem c3741t_closed : every (GhostNGram.checkLocal c3741M c3741S 1) c3741t.values = true := by
  decide +kernel
noncomputable def c3741 : VerifiedNonhalting4 := ⟨c3741M,
  GhostNGram.check_neverHalts c3741M c3741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3741t_closed)⟩
noncomputable def c3742M : Machine 4 := unpackMachine4 393356677
noncomputable def c3742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f0c80ce333800dc034c3c00c003c03c4c32
noncomputable def c3742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3742t⟩
theorem c3742t_closed : every (GhostNGram.checkLocal c3742M c3742S 1) c3742t.values = true := by
  decide +kernel
noncomputable def c3742 : VerifiedNonhalting4 := ⟨c3742M,
  GhostNGram.check_neverHalts c3742M c3742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3742t_closed)⟩
noncomputable def c3743M : Machine 4 := unpackMachine4 457356677
noncomputable def c3743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc340f1003700d30f0f3c00c0c303cc0031
noncomputable def c3743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c003300c303f3c8ccec337c32fcc8fce
noncomputable def c3743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3743tl c3743tr
noncomputable def c3743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3743t⟩
theorem c3743tl_closed : every (GhostNGram.checkLocal c3743M c3743S 1) c3743tl.values = true := by
  decide +kernel
theorem c3743tr_closed : every (GhostNGram.checkLocal c3743M c3743S 1) c3743tr.values = true := by
  decide +kernel
theorem c3743t_closed : every (GhostNGram.checkLocal c3743M c3743S 1) c3743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3743tl c3743tr (by decide +kernel) c3743tl_closed c3743tr_closed
noncomputable def c3743 : VerifiedNonhalting4 := ⟨c3743M,
  GhostNGram.check_neverHalts c3743M c3743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3743t_closed)⟩
noncomputable def c3744M : Machine 4 := unpackMachine4 521356677
noncomputable def c3744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cdc03433103c730d3cf0ff030f0f3000c0c3033c0031
noncomputable def c3744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cf033f3800e3338c030fc80f2f3cbc32cf34032fccbff2
noncomputable def c3744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3744tl c3744tr
noncomputable def c3744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3744t⟩
theorem c3744tl_closed : every (GhostNGram.checkLocal c3744M c3744S 1) c3744tl.values = true := by
  decide +kernel
theorem c3744tr_closed : every (GhostNGram.checkLocal c3744M c3744S 1) c3744tr.values = true := by
  decide +kernel
theorem c3744t_closed : every (GhostNGram.checkLocal c3744M c3744S 1) c3744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3744tl c3744tr (by decide +kernel) c3744tl_closed c3744tr_closed
noncomputable def c3744 : VerifiedNonhalting4 := ⟨c3744M,
  GhostNGram.check_neverHalts c3744M c3744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3744t_closed)⟩
noncomputable def c3745M : Machine 4 := unpackMachine4 1033356677
noncomputable def c3745tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c4c00d333f0c031003c400fc303f0303c000c33030cc0f00cfc
noncomputable def c3745tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333ccccf30ce0c0cf30330cc3b330e3c0c8300ecc03830ce
noncomputable def c3745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c3745tl c3745tr
noncomputable def c3745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c3745t⟩
theorem c3745tl_closed : every (GhostNGram.checkLocal c3745M c3745S 2) c3745tl.values = true := by
  decide +kernel
theorem c3745tr_closed : every (GhostNGram.checkLocal c3745M c3745S 2) c3745tr.values = true := by
  decide +kernel
theorem c3745t_closed : every (GhostNGram.checkLocal c3745M c3745S 2) c3745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c3745tl c3745tr (by decide +kernel) c3745tl_closed c3745tr_closed
noncomputable def c3745 : VerifiedNonhalting4 := ⟨c3745M,
  GhostNGram.check_neverHalts c3745M c3745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3745t_closed)⟩
noncomputable def c3746M : Machine 4 := unpackMachine4 1097356677
noncomputable def c3746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cccc330cccccefccbcf23f3b0cdcc340cd03c403030f0f3cc037c32
noncomputable def c3746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3746t⟩
theorem c3746t_closed : every (GhostNGram.checkLocal c3746M c3746S 1) c3746t.values = true := by
  decide +kernel
noncomputable def c3746 : VerifiedNonhalting4 := ⟨c3746M,
  GhostNGram.check_neverHalts c3746M c3746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3746t_closed)⟩
noncomputable def c3747M : Machine 4 := unpackMachine4 201436677
noncomputable def c3747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fdf0c803dc0f40fd00c40f100c0c3030f30f1
noncomputable def c3747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc30f0f3c333380c3c0380cec33b0c3
noncomputable def c3747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c3747tl c3747tr
noncomputable def c3747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3747t⟩
theorem c3747tl_closed : every (GhostNGram.checkLocal c3747M c3747S 1) c3747tl.values = true := by
  decide +kernel
theorem c3747tr_closed : every (GhostNGram.checkLocal c3747M c3747S 1) c3747tr.values = true := by
  decide +kernel
theorem c3747t_closed : every (GhostNGram.checkLocal c3747M c3747S 1) c3747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c3747tl c3747tr (by decide +kernel) c3747tl_closed c3747tr_closed
noncomputable def c3747 : VerifiedNonhalting4 := ⟨c3747M,
  GhostNGram.check_neverHalts c3747M c3747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3747t_closed)⟩
noncomputable def c3748M : Machine 4 := unpackMachine4 393436677
noncomputable def c3748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdccf40fdc3f4f3c03c4c3c00c03300cf303d
noncomputable def c3748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0c3ce3f38cc33fcbff2fcc8cf2f3c8cce
noncomputable def c3748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3748tl c3748tr
noncomputable def c3748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3748t⟩
theorem c3748tl_closed : every (GhostNGram.checkLocal c3748M c3748S 1) c3748tl.values = true := by
  decide +kernel
theorem c3748tr_closed : every (GhostNGram.checkLocal c3748M c3748S 1) c3748tr.values = true := by
  decide +kernel
theorem c3748t_closed : every (GhostNGram.checkLocal c3748M c3748S 1) c3748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3748tl c3748tr (by decide +kernel) c3748tl_closed c3748tr_closed
noncomputable def c3748 : VerifiedNonhalting4 := ⟨c3748M,
  GhostNGram.check_neverHalts c3748M c3748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3748t_closed)⟩
noncomputable def c3749M : Machine 4 := unpackMachine4 457436677
noncomputable def c3749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333dc3f40f1c0f433d30f0f3c00c0cf03fc0331
noncomputable def c3749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0cfce030ccc3f3cbff2cff7c32fcc8cce
noncomputable def c3749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3749tl c3749tr
noncomputable def c3749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3749t⟩
theorem c3749tl_closed : every (GhostNGram.checkLocal c3749M c3749S 1) c3749tl.values = true := by
  decide +kernel
theorem c3749tr_closed : every (GhostNGram.checkLocal c3749M c3749S 1) c3749tr.values = true := by
  decide +kernel
theorem c3749t_closed : every (GhostNGram.checkLocal c3749M c3749S 1) c3749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3749tl c3749tr (by decide +kernel) c3749tl_closed c3749tr_closed
noncomputable def c3749 : VerifiedNonhalting4 := ⟨c3749M,
  GhostNGram.check_neverHalts c3749M c3749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3749t_closed)⟩
noncomputable def c3750M : Machine 4 := unpackMachine4 521436677
noncomputable def c3750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c30e333b03d00c0c3c03c7c32
noncomputable def c3750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3750t⟩
theorem c3750t_closed : every (GhostNGram.checkLocal c3750M c3750S 1) c3750t.values = true := by
  decide +kernel
noncomputable def c3750 : VerifiedNonhalting4 := ⟨c3750M,
  GhostNGram.check_neverHalts c3750M c3750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3750t_closed)⟩
noncomputable def c3751M : Machine 4 := unpackMachine4 841436677
noncomputable def c3751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c703d03f703100c0c3030f00f1
noncomputable def c3751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3f038ccef33bcf3
noncomputable def c3751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3751tl c3751tr
noncomputable def c3751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3751t⟩
theorem c3751tl_closed : every (GhostNGram.checkLocal c3751M c3751S 1) c3751tl.values = true := by
  decide +kernel
theorem c3751tr_closed : every (GhostNGram.checkLocal c3751M c3751S 1) c3751tr.values = true := by
  decide +kernel
theorem c3751t_closed : every (GhostNGram.checkLocal c3751M c3751S 1) c3751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3751tl c3751tr (by decide +kernel) c3751tl_closed c3751tr_closed
noncomputable def c3751 : VerifiedNonhalting4 := ⟨c3751M,
  GhostNGram.check_neverHalts c3751M c3751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3751t_closed)⟩
noncomputable def c3752M : Machine 4 := unpackMachine4 1033436677
noncomputable def c3752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cfc3233380f100c0c3c0ff303d
noncomputable def c3752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3752t⟩
theorem c3752t_closed : every (GhostNGram.checkLocal c3752M c3752S 1) c3752t.values = true := by
  decide +kernel
noncomputable def c3752 : VerifiedNonhalting4 := ⟨c3752M,
  GhostNGram.check_neverHalts c3752M c3752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3752t_closed)⟩
noncomputable def c3753M : Machine 4 := unpackMachine4 2575732677
noncomputable def c3753tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0f0333cf0cc0303c3c0f00330c0cc3c030000c0c0300c0c0c330
noncomputable def c3753tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1c33c730f13c3c7f0f1003c700f13ccf3f33cc00c430f1
noncomputable def c3753tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c3753tll c3753tlr
noncomputable def c3753trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3cbf0f2c0334f032fc0cbfcf1c00373cf1f33c43cf13f3c400cd
noncomputable def c3753trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cff033ff3ce3003fc00f0cf3b33cecc338f0cefc338f3ce
noncomputable def c3753tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c3753trl c3753trr
noncomputable def c3753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c3753tl c3753tr
noncomputable def c3753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3753t⟩
theorem c3753tll_closed : every (GhostNGram.checkLocal c3753M c3753S 2) c3753tll.values = true := by
  decide +kernel
theorem c3753tlr_closed : every (GhostNGram.checkLocal c3753M c3753S 2) c3753tlr.values = true := by
  decide +kernel
theorem c3753tl_closed : every (GhostNGram.checkLocal c3753M c3753S 2) c3753tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c3753tll c3753tlr (by decide +kernel) c3753tll_closed c3753tlr_closed
theorem c3753trl_closed : every (GhostNGram.checkLocal c3753M c3753S 2) c3753trl.values = true := by
  decide +kernel
theorem c3753trr_closed : every (GhostNGram.checkLocal c3753M c3753S 2) c3753trr.values = true := by
  decide +kernel
theorem c3753tr_closed : every (GhostNGram.checkLocal c3753M c3753S 2) c3753tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c3753trl c3753trr (by decide +kernel) c3753trl_closed c3753trr_closed
theorem c3753t_closed : every (GhostNGram.checkLocal c3753M c3753S 2) c3753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c3753tl c3753tr (by decide +kernel) c3753tl_closed c3753tr_closed
noncomputable def c3753 : VerifiedNonhalting4 := ⟨c3753M,
  GhostNGram.check_neverHalts c3753M c3753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3753t_closed)⟩
noncomputable def c3754M : Machine 4 := unpackMachine4 2575748677
noncomputable def c3754tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1539ce080e9006c85d01520000e080001ce73822aa40000a040000003281000000006015228000180000a0001230aa90003615
noncomputable def c3754tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x70d97957015401b2f280070d90bca0154000247c0028d97aaa00010bd4e0800032f5716000a001d4980003217aba
noncomputable def c3754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99251074) c3754tl c3754tr
noncomputable def c3754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x190b8d9785ea36400365ea7a9ce739c0018000), (unpackWindows 5 3 5 0x1552001c02a80028000), c3754t⟩
theorem c3754tl_closed : every (GhostNGram.checkLocal c3754M c3754S 2) c3754tl.values = true := by
  decide +kernel
theorem c3754tr_closed : every (GhostNGram.checkLocal c3754M c3754S 2) c3754tr.values = true := by
  decide +kernel
theorem c3754t_closed : every (GhostNGram.checkLocal c3754M c3754S 2) c3754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99251074) c3754tl c3754tr (by decide +kernel) c3754tl_closed c3754tr_closed
noncomputable def c3754 : VerifiedNonhalting4 := ⟨c3754M,
  GhostNGram.check_neverHalts c3754M c3754S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3754t_closed)⟩
noncomputable def c3755M : Machine 4 := unpackMachine4 2575812677
noncomputable def c3755tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff1003c700f1fcff333fc3cff300310c0f0c3f0f0fc003f0000c03030c0fc033fc
noncomputable def c3755tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00ffc338c00fcc338f0320c338f0ce003f4fff1fffc43ff133fc7cff1cffc700fd
noncomputable def c3755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200689) c3755tl c3755tr
noncomputable def c3755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3755t⟩
theorem c3755tl_closed : every (GhostNGram.checkLocal c3755M c3755S 2) c3755tl.values = true := by
  decide +kernel
theorem c3755tr_closed : every (GhostNGram.checkLocal c3755M c3755S 2) c3755tr.values = true := by
  decide +kernel
theorem c3755t_closed : every (GhostNGram.checkLocal c3755M c3755S 2) c3755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200689) c3755tl c3755tr (by decide +kernel) c3755tl_closed c3755tr_closed
noncomputable def c3755 : VerifiedNonhalting4 := ⟨c3755M,
  GhostNGram.check_neverHalts c3755M c3755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3755t_closed)⟩
noncomputable def c3756M : Machine 4 := unpackMachine4 2575828677
noncomputable def c3756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdf0c803d03f70fd00c40f100c0c3030f30f1
noncomputable def c3756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3cec03c0cf3fc8ccec3c83f2cfc83ce
noncomputable def c3756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3756tl c3756tr
noncomputable def c3756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3756t⟩
theorem c3756tl_closed : every (GhostNGram.checkLocal c3756M c3756S 1) c3756tl.values = true := by
  decide +kernel
theorem c3756tr_closed : every (GhostNGram.checkLocal c3756M c3756S 1) c3756tr.values = true := by
  decide +kernel
theorem c3756t_closed : every (GhostNGram.checkLocal c3756M c3756S 1) c3756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3756tl c3756tr (by decide +kernel) c3756tl_closed c3756tr_closed
noncomputable def c3756 : VerifiedNonhalting4 := ⟨c3756M,
  GhostNGram.check_neverHalts c3756M c3756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3756t_closed)⟩
noncomputable def c3757M : Machine 4 := unpackMachine4 3855684677
noncomputable def c3757tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4eb338200007acd8580001ce73820001339ce08000566738201520000e08aa8000038200000000600002800048c0000000ca060e80000382
noncomputable def c3757tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1803d613c0c800077560154000207d907000081f0154001eb099070007ac2000a03d66a800056759b2032003d66e80061eb3ac2
noncomputable def c3757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671118630) c3757tl c3757tr
noncomputable def c3757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x567501eb3accf59d66799ce739c0038000), (unpackWindows 6 3 5 0xc8320e001802a80028000), c3757t⟩
theorem c3757tl_closed : every (GhostNGram.checkLocal c3757M c3757S 2) c3757tl.values = true := by
  decide +kernel
theorem c3757tr_closed : every (GhostNGram.checkLocal c3757M c3757S 2) c3757tr.values = true := by
  decide +kernel
theorem c3757t_closed : every (GhostNGram.checkLocal c3757M c3757S 2) c3757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671118630) c3757tl c3757tr (by decide +kernel) c3757tl_closed c3757tr_closed
noncomputable def c3757 : VerifiedNonhalting4 := ⟨c3757M,
  GhostNGram.check_neverHalts c3757M c3757S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3757t_closed)⟩
noncomputable def c3758M : Machine 4 := unpackMachine4 5519684677
noncomputable def c3758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03cccef3c7c32f3380f1c3c4c3c00c3030f0f0cf1
noncomputable def c3758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3758t⟩
theorem c3758t_closed : every (GhostNGram.checkLocal c3758M c3758S 1) c3758t.values = true := by
  decide +kernel
noncomputable def c3758 : VerifiedNonhalting4 := ⟨c3758M,
  GhostNGram.check_neverHalts c3758M c3758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3758t_closed)⟩
noncomputable def c3759M : Machine 4 := unpackMachine4 7695732677
noncomputable def c3759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f00fcc3cccefccbcf23f380cd3cf00f13cc003030c033030f3c32
noncomputable def c3759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3759t⟩
theorem c3759t_closed : every (GhostNGram.checkLocal c3759M c3759S 1) c3759t.values = true := by
  decide +kernel
noncomputable def c3759 : VerifiedNonhalting4 := ⟨c3759M,
  GhostNGram.check_neverHalts c3759M c3759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3759t_closed)⟩
noncomputable def c3760M : Machine 4 := unpackMachine4 7695748677
noncomputable def c3760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc80cdf0c833230f0f3c00c0c303cc00f1
noncomputable def c3760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33cccef3c83f2ffc8fce
noncomputable def c3760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3760tl c3760tr
noncomputable def c3760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3760t⟩
theorem c3760tl_closed : every (GhostNGram.checkLocal c3760M c3760S 1) c3760tl.values = true := by
  decide +kernel
theorem c3760tr_closed : every (GhostNGram.checkLocal c3760M c3760S 1) c3760tr.values = true := by
  decide +kernel
theorem c3760t_closed : every (GhostNGram.checkLocal c3760M c3760S 1) c3760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3760tl c3760tr (by decide +kernel) c3760tl_closed c3760tr_closed
noncomputable def c3760 : VerifiedNonhalting4 := ⟨c3760M,
  GhostNGram.check_neverHalts c3760M c3760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3760t_closed)⟩
noncomputable def c3761M : Machine 4 := unpackMachine4 7695812677
noncomputable def c3761t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf003cf0ce3003cf032003f430fd0c33800f100ff033fc00fc000300c0c0f0300c0f00ff1
noncomputable def c3761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3761t⟩
theorem c3761t_closed : every (GhostNGram.checkLocal c3761M c3761S 2) c3761t.values = true := by
  decide +kernel
noncomputable def c3761 : VerifiedNonhalting4 := ⟨c3761M,
  GhostNGram.check_neverHalts c3761M c3761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3761t_closed)⟩
noncomputable def c3762M : Machine 4 := unpackMachine4 7695828677
noncomputable def c3762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff0c83f233380f100c0c3030f00fd
noncomputable def c3762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3762t⟩
theorem c3762t_closed : every (GhostNGram.checkLocal c3762M c3762S 1) c3762t.values = true := by
  decide +kernel
noncomputable def c3762 : VerifiedNonhalting4 := ⟨c3762M,
  GhostNGram.check_neverHalts c3762M c3762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3762t_closed)⟩
noncomputable def c3763M : Machine 4 := unpackMachine4 8975732677
noncomputable def c3763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3334f3103c4c310cf0f3c0cc7ff0f3c0ff0fcc0030f0c033033c0c3c
noncomputable def c3763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3f30f3f3b00f033ccce3fcbff233c8fcdf0cbf32f3c83ce
noncomputable def c3763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3763tl c3763tr
noncomputable def c3763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3763t⟩
theorem c3763tl_closed : every (GhostNGram.checkLocal c3763M c3763S 1) c3763tl.values = true := by
  decide +kernel
theorem c3763tr_closed : every (GhostNGram.checkLocal c3763M c3763S 1) c3763tr.values = true := by
  decide +kernel
theorem c3763t_closed : every (GhostNGram.checkLocal c3763M c3763S 1) c3763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3763tl c3763tr (by decide +kernel) c3763tl_closed c3763tr_closed
noncomputable def c3763 : VerifiedNonhalting4 := ⟨c3763M,
  GhostNGram.check_neverHalts c3763M c3763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3763t_closed)⟩
noncomputable def c3764M : Machine 4 := unpackMachine4 8975812677
noncomputable def c3764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03ccfdf0c8cce0ff0c3100c3c3030f00f1
noncomputable def c3764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3764t⟩
theorem c3764t_closed : every (GhostNGram.checkLocal c3764M c3764S 1) c3764t.values = true := by
  decide +kernel
noncomputable def c3764 : VerifiedNonhalting4 := ⟨c3764M,
  GhostNGram.check_neverHalts c3764M c3764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3764t_closed)⟩
noncomputable def c3765M : Machine 4 := unpackMachine4 8975820677
noncomputable def c3765tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3f400f103fc4f3310c0c4f0313fcc433fcfffc0303cfc3c000303c0c3f030fcfc03ffc
noncomputable def c3765tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3f3fc0cff0f3cc00f3cf38ffcef003c30ce3fff4f03203ff403fd0cff4f3fd0fff4f0ce
noncomputable def c3765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c3765tl c3765tr
noncomputable def c3765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3765t⟩
theorem c3765tl_closed : every (GhostNGram.checkLocal c3765M c3765S 2) c3765tl.values = true := by
  decide +kernel
theorem c3765tr_closed : every (GhostNGram.checkLocal c3765M c3765S 2) c3765tr.values = true := by
  decide +kernel
theorem c3765t_closed : every (GhostNGram.checkLocal c3765M c3765S 2) c3765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c3765tl c3765tr (by decide +kernel) c3765tl_closed c3765tr_closed
noncomputable def c3765 : VerifiedNonhalting4 := ⟨c3765M,
  GhostNGram.check_neverHalts c3765M c3765S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3765t_closed)⟩
noncomputable def c3766M : Machine 4 := unpackMachine4 11919684677
noncomputable def c3766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f3338003300cc32f0c8c3c00c003c03c40ce
noncomputable def c3766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3766t⟩
theorem c3766t_closed : every (GhostNGram.checkLocal c3766M c3766S 1) c3766t.values = true := by
  decide +kernel
noncomputable def c3766 : VerifiedNonhalting4 := ⟨c3766M,
  GhostNGram.check_neverHalts c3766M c3766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3766t_closed)⟩
noncomputable def c3767M : Machine 4 := unpackMachine4 14095732677
noncomputable def c3767tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4c0cd0ccf3333c003c733300c0f00330000c330300ccc3303c
noncomputable def c3767tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0ff333fc33ceccf38c03f3f3c830ce33334f0323c3cb30ce
noncomputable def c3767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c3767tl c3767tr
noncomputable def c3767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c3767t⟩
theorem c3767tl_closed : every (GhostNGram.checkLocal c3767M c3767S 2) c3767tl.values = true := by
  decide +kernel
theorem c3767tr_closed : every (GhostNGram.checkLocal c3767M c3767S 2) c3767tr.values = true := by
  decide +kernel
theorem c3767t_closed : every (GhostNGram.checkLocal c3767M c3767S 2) c3767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c3767tl c3767tr (by decide +kernel) c3767tl_closed c3767tr_closed
noncomputable def c3767 : VerifiedNonhalting4 := ⟨c3767M,
  GhostNGram.check_neverHalts c3767M c3767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3767t_closed)⟩
noncomputable def c3768M : Machine 4 := unpackMachine4 14095748677
noncomputable def c3768tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cd03f34303c003c4c0cd0f3c033f0000c330300c3c03ff0
noncomputable def c3768tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc0cce300fc033f00fc80ff20ccc80f32033c830ce
noncomputable def c3768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c3768tl c3768tr
noncomputable def c3768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c3768t⟩
theorem c3768tl_closed : every (GhostNGram.checkLocal c3768M c3768S 2) c3768tl.values = true := by
  decide +kernel
theorem c3768tr_closed : every (GhostNGram.checkLocal c3768M c3768S 2) c3768tr.values = true := by
  decide +kernel
theorem c3768t_closed : every (GhostNGram.checkLocal c3768M c3768S 2) c3768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c3768tl c3768tr (by decide +kernel) c3768tl_closed c3768tr_closed
noncomputable def c3768 : VerifiedNonhalting4 := ⟨c3768M,
  GhostNGram.check_neverHalts c3768M c3768S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3768t_closed)⟩
noncomputable def c3769M : Machine 4 := unpackMachine4 15375732677
noncomputable def c3769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f1303733c30c40f1c0f0c3c00c3c3000f033c
noncomputable def c3769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303f03fc3cecf3803f033b0ce30cbc3233c8cce
noncomputable def c3769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3769tl c3769tr
noncomputable def c3769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3769t⟩
theorem c3769tl_closed : every (GhostNGram.checkLocal c3769M c3769S 1) c3769tl.values = true := by
  decide +kernel
theorem c3769tr_closed : every (GhostNGram.checkLocal c3769M c3769S 1) c3769tr.values = true := by
  decide +kernel
theorem c3769t_closed : every (GhostNGram.checkLocal c3769M c3769S 1) c3769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3769tl c3769tr (by decide +kernel) c3769tl_closed c3769tr_closed
noncomputable def c3769 : VerifiedNonhalting4 := ⟨c3769M,
  GhostNGram.check_neverHalts c3769M c3769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3769t_closed)⟩
noncomputable def c3770M : Machine 4 := unpackMachine4 15375756677
noncomputable def c3770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7c3c00c3c3030f0c31
noncomputable def c3770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cffccef337c32333b03f
noncomputable def c3770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3770tl c3770tr
noncomputable def c3770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3770t⟩
theorem c3770tl_closed : every (GhostNGram.checkLocal c3770M c3770S 1) c3770tl.values = true := by
  decide +kernel
theorem c3770tr_closed : every (GhostNGram.checkLocal c3770M c3770S 1) c3770tr.values = true := by
  decide +kernel
theorem c3770t_closed : every (GhostNGram.checkLocal c3770M c3770S 1) c3770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3770tl c3770tr (by decide +kernel) c3770tl_closed c3770tr_closed
noncomputable def c3770 : VerifiedNonhalting4 := ⟨c3770M,
  GhostNGram.check_neverHalts c3770M c3770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3770t_closed)⟩
noncomputable def c3771M : Machine 4 := unpackMachine4 15375812677
noncomputable def c3771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333b03fc3c4cfdf0cb3fc30c4c3c00c3c300ff00f1
noncomputable def c3771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3771t⟩
theorem c3771t_closed : every (GhostNGram.checkLocal c3771M c3771S 1) c3771t.values = true := by
  decide +kernel
noncomputable def c3771 : VerifiedNonhalting4 := ⟨c3771M,
  GhostNGram.check_neverHalts c3771M c3771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3771t_closed)⟩
noncomputable def c3772M : Machine 4 := unpackMachine4 15375820677
noncomputable def c3772tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc4fff1003c40ff10ffc4f3fcfcff0303c000c0f0300cff33031
noncomputable def c3772tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300ffc03fcc338f0cefc33bc3fd3c0c803fd0c3f730fd30ff430ce
noncomputable def c3772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3772tl c3772tr
noncomputable def c3772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3772t⟩
theorem c3772tl_closed : every (GhostNGram.checkLocal c3772M c3772S 2) c3772tl.values = true := by
  decide +kernel
theorem c3772tr_closed : every (GhostNGram.checkLocal c3772M c3772S 2) c3772tr.values = true := by
  decide +kernel
theorem c3772t_closed : every (GhostNGram.checkLocal c3772M c3772S 2) c3772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3772tl c3772tr (by decide +kernel) c3772tl_closed c3772tr_closed
noncomputable def c3772 : VerifiedNonhalting4 := ⟨c3772M,
  GhostNGram.check_neverHalts c3772M c3772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3772t_closed)⟩
noncomputable def c3773M : Machine 4 := unpackMachine4 15375828677
noncomputable def c3773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f70f130f4c3100c3c3030f00f1
noncomputable def c3773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03fc0fc3ce033b0ce333b3ce
noncomputable def c3773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3773tl c3773tr
noncomputable def c3773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3773t⟩
theorem c3773tl_closed : every (GhostNGram.checkLocal c3773M c3773S 1) c3773tl.values = true := by
  decide +kernel
theorem c3773tr_closed : every (GhostNGram.checkLocal c3773M c3773S 1) c3773tr.values = true := by
  decide +kernel
theorem c3773t_closed : every (GhostNGram.checkLocal c3773M c3773S 1) c3773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3773tl c3773tr (by decide +kernel) c3773tl_closed c3773tr_closed
noncomputable def c3773 : VerifiedNonhalting4 := ⟨c3773M,
  GhostNGram.check_neverHalts c3773M c3773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3773t_closed)⟩
noncomputable def c3774M : Machine 4 := unpackMachine4 15375836677
noncomputable def c3774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3fff0c8ccec0fc0f1c3c4c3c00c3c3030c4cfd
noncomputable def c3774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3774t⟩
theorem c3774t_closed : every (GhostNGram.checkLocal c3774M c3774S 1) c3774t.values = true := by
  decide +kernel
noncomputable def c3774 : VerifiedNonhalting4 := ⟨c3774M,
  GhostNGram.check_neverHalts c3774M c3774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3774t_closed)⟩
noncomputable def c3775M : Machine 4 := unpackMachine4 20495700677
noncomputable def c3775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333b03f03343cdf0c803103c4cf000c0c3030f000d
noncomputable def c3775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3775t⟩
theorem c3775t_closed : every (GhostNGram.checkLocal c3775M c3775S 1) c3775t.values = true := by
  decide +kernel
noncomputable def c3775 : VerifiedNonhalting4 := ⟨c3775M,
  GhostNGram.check_neverHalts c3775M c3775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3775t_closed)⟩
noncomputable def c3776M : Machine 4 := unpackMachine4 20495716677
noncomputable def c3776tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc0f3f003fc003f0000c030f03c3c033f0
noncomputable def c3776tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3403cd0cf3400f10c0f033fc0fff00ff1
noncomputable def c3776tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c3776tll c3776tlr
noncomputable def c3776tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3ffc0fff33ffcc3fff03fc03fff0ffc00ff300ffc03f3cf38f0320c338f0ce3ff38c0ff
noncomputable def c3776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c3776tl c3776tr
noncomputable def c3776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3776t⟩
theorem c3776tll_closed : every (GhostNGram.checkLocal c3776M c3776S 2) c3776tll.values = true := by
  decide +kernel
theorem c3776tlr_closed : every (GhostNGram.checkLocal c3776M c3776S 2) c3776tlr.values = true := by
  decide +kernel
theorem c3776tl_closed : every (GhostNGram.checkLocal c3776M c3776S 2) c3776tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c3776tll c3776tlr (by decide +kernel) c3776tll_closed c3776tlr_closed
theorem c3776tr_closed : every (GhostNGram.checkLocal c3776M c3776S 2) c3776tr.values = true := by
  decide +kernel
theorem c3776t_closed : every (GhostNGram.checkLocal c3776M c3776S 2) c3776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c3776tl c3776tr (by decide +kernel) c3776tl_closed c3776tr_closed
noncomputable def c3776 : VerifiedNonhalting4 := ⟨c3776M,
  GhostNGram.check_neverHalts c3776M c3776S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3776t_closed)⟩
noncomputable def c3777M : Machine 4 := unpackMachine4 20495732677
noncomputable def c3777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323cf00f10f34ff000c033033c0c3c
noncomputable def c3777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3fcfcef3cbff2333b03f
noncomputable def c3777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3777tl c3777tr
noncomputable def c3777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3777t⟩
theorem c3777tl_closed : every (GhostNGram.checkLocal c3777M c3777S 1) c3777tl.values = true := by
  decide +kernel
theorem c3777tr_closed : every (GhostNGram.checkLocal c3777M c3777S 1) c3777tr.values = true := by
  decide +kernel
theorem c3777t_closed : every (GhostNGram.checkLocal c3777M c3777S 1) c3777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3777tl c3777tr (by decide +kernel) c3777tl_closed c3777tr_closed
noncomputable def c3777 : VerifiedNonhalting4 := ⟨c3777M,
  GhostNGram.check_neverHalts c3777M c3777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3777t_closed)⟩
noncomputable def c3778M : Machine 4 := unpackMachine4 20495740677
noncomputable def c3778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fc3cdf0c8cce30f033100c0cf03fc00f1
noncomputable def c3778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3778t⟩
theorem c3778t_closed : every (GhostNGram.checkLocal c3778M c3778S 1) c3778t.values = true := by
  decide +kernel
noncomputable def c3778 : VerifiedNonhalting4 := ⟨c3778M,
  GhostNGram.check_neverHalts c3778M c3778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3778t_closed)⟩
noncomputable def c3779M : Machine 4 := unpackMachine4 20495748677
noncomputable def c3779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc83cdf0c833230f0f3c00c0cf03fc00f1
noncomputable def c3779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3fcccef3c83f2ffc8fce
noncomputable def c3779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3779tl c3779tr
noncomputable def c3779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3779t⟩
theorem c3779tl_closed : every (GhostNGram.checkLocal c3779M c3779S 1) c3779tl.values = true := by
  decide +kernel
theorem c3779tr_closed : every (GhostNGram.checkLocal c3779M c3779S 1) c3779tr.values = true := by
  decide +kernel
theorem c3779t_closed : every (GhostNGram.checkLocal c3779M c3779S 1) c3779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3779tl c3779tr (by decide +kernel) c3779tl_closed c3779tr_closed
noncomputable def c3779 : VerifiedNonhalting4 := ⟨c3779M,
  GhostNGram.check_neverHalts c3779M c3779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3779t_closed)⟩
noncomputable def c3780M : Machine 4 := unpackMachine4 20495780677
noncomputable def c3780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3103c7cf000c3c3033c0c3c
noncomputable def c3780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcccef33bffdf3f43fd3ff7c32
noncomputable def c3780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3780tl c3780tr
noncomputable def c3780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3780t⟩
theorem c3780tl_closed : every (GhostNGram.checkLocal c3780M c3780S 1) c3780tl.values = true := by
  decide +kernel
theorem c3780tr_closed : every (GhostNGram.checkLocal c3780M c3780S 1) c3780tr.values = true := by
  decide +kernel
theorem c3780t_closed : every (GhostNGram.checkLocal c3780M c3780S 1) c3780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3780tl c3780tr (by decide +kernel) c3780tl_closed c3780tr_closed
noncomputable def c3780 : VerifiedNonhalting4 := ⟨c3780M,
  GhostNGram.check_neverHalts c3780M c3780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3780t_closed)⟩
noncomputable def c3781M : Machine 4 := unpackMachine4 20495788677
noncomputable def c3781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffc3233380f100c0cf030f03fd
noncomputable def c3781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3781t⟩
theorem c3781t_closed : every (GhostNGram.checkLocal c3781M c3781S 1) c3781t.values = true := by
  decide +kernel
noncomputable def c3781 : VerifiedNonhalting4 := ⟨c3781M,
  GhostNGram.check_neverHalts c3781M c3781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3781t_closed)⟩
noncomputable def c3782M : Machine 4 := unpackMachine4 20495796677
noncomputable def c3782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc32333b03f0ff00f100c0cf030f03fd
noncomputable def c3782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3782t⟩
theorem c3782t_closed : every (GhostNGram.checkLocal c3782M c3782S 1) c3782t.values = true := by
  decide +kernel
noncomputable def c3782 : VerifiedNonhalting4 := ⟨c3782M,
  GhostNGram.check_neverHalts c3782M c3782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3782t_closed)⟩
noncomputable def c3783M : Machine 4 := unpackMachine4 20495812677
noncomputable def c3783tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff40ff100ff43ffc0cff00ffc003c4fff003fc03ff00cfc000300c3c0f0f03cfc0303c
noncomputable def c3783tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3fffc3ff33fffc0fff00fcc0ff30ffcffce3cf383fce3c3383ffd3c0c830ce0cf38c03f
noncomputable def c3783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c3783tl c3783tr
noncomputable def c3783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3783t⟩
theorem c3783tl_closed : every (GhostNGram.checkLocal c3783M c3783S 2) c3783tl.values = true := by
  decide +kernel
theorem c3783tr_closed : every (GhostNGram.checkLocal c3783M c3783S 2) c3783tr.values = true := by
  decide +kernel
theorem c3783t_closed : every (GhostNGram.checkLocal c3783M c3783S 2) c3783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c3783tl c3783tr (by decide +kernel) c3783tl_closed c3783tr_closed
noncomputable def c3783 : VerifiedNonhalting4 := ⟨c3783M,
  GhostNGram.check_neverHalts c3783M c3783S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3783t_closed)⟩
noncomputable def c3784M : Machine 4 := unpackMachine4 20495820677
noncomputable def c3784tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff433fd0fff000f103fc4fff00c0f0f0f0000c030f03cfc033fc
noncomputable def c3784tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3fff3ffcc03ff00ffc0ff3c338f3ce0fff4f0320c338ffce
noncomputable def c3784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c3784tl c3784tr
noncomputable def c3784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3784t⟩
theorem c3784tl_closed : every (GhostNGram.checkLocal c3784M c3784S 2) c3784tl.values = true := by
  decide +kernel
theorem c3784tr_closed : every (GhostNGram.checkLocal c3784M c3784S 2) c3784tr.values = true := by
  decide +kernel
theorem c3784t_closed : every (GhostNGram.checkLocal c3784M c3784S 2) c3784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c3784tl c3784tr (by decide +kernel) c3784tl_closed c3784tr_closed
noncomputable def c3784 : VerifiedNonhalting4 := ⟨c3784M,
  GhostNGram.check_neverHalts c3784M c3784S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3784t_closed)⟩
noncomputable def c3785M : Machine 4 := unpackMachine4 20495828677
noncomputable def c3785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff0c83f233380f100c0cf030f03fd
noncomputable def c3785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3785t⟩
theorem c3785t_closed : every (GhostNGram.checkLocal c3785M c3785S 1) c3785t.values = true := by
  decide +kernel
noncomputable def c3785 : VerifiedNonhalting4 := ⟨c3785M,
  GhostNGram.check_neverHalts c3785M c3785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3785t_closed)⟩
noncomputable def c3786M : Machine 4 := unpackMachine4 24719684677
noncomputable def c3786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff2fcc8cf2f3c8f3c03c4c3c00c03300cf3c32
noncomputable def c3786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff0f0cfc30f38fce330f03f
noncomputable def c3786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3786tl c3786tr
noncomputable def c3786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3786t⟩
theorem c3786tl_closed : every (GhostNGram.checkLocal c3786M c3786S 1) c3786tl.values = true := by
  decide +kernel
theorem c3786tr_closed : every (GhostNGram.checkLocal c3786M c3786S 1) c3786tr.values = true := by
  decide +kernel
theorem c3786t_closed : every (GhostNGram.checkLocal c3786M c3786S 1) c3786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3786tl c3786tr (by decide +kernel) c3786tl_closed c3786tr_closed
noncomputable def c3786 : VerifiedNonhalting4 := ⟨c3786M,
  GhostNGram.check_neverHalts c3786M c3786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3786t_closed)⟩
noncomputable def c3787M : Machine 4 := unpackMachine4 25359684677
noncomputable def c3787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccce33cc0f100c0c3c0ff3c32
noncomputable def c3787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3787t⟩
theorem c3787t_closed : every (GhostNGram.checkLocal c3787M c3787S 1) c3787t.values = true := by
  decide +kernel
noncomputable def c3787 : VerifiedNonhalting4 := ⟨c3787M,
  GhostNGram.check_neverHalts c3787M c3787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3787t_closed)⟩
noncomputable def c3788M : Machine 4 := unpackMachine4 22084677
noncomputable def c3788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfce33383ce3fc8cf2f3cbff2f0c8f3c03c4c3c00c03300cf3f32
noncomputable def c3788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3788t⟩
theorem c3788t_closed : every (GhostNGram.checkLocal c3788M c3788S 1) c3788t.values = true := by
  decide +kernel
noncomputable def c3788 : VerifiedNonhalting4 := ⟨c3788M,
  GhostNGram.check_neverHalts c3788M c3788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3788t_closed)⟩
noncomputable def c3789M : Machine 4 := unpackMachine4 409316677
noncomputable def c3789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c3333bcf2ffc8fcef0c80f10c34c3c00c03303cf3f32
noncomputable def c3789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3789t⟩
theorem c3789t_closed : every (GhostNGram.checkLocal c3789M c3789S 1) c3789t.values = true := by
  decide +kernel
noncomputable def c3789 : VerifiedNonhalting4 := ⟨c3789M,
  GhostNGram.check_neverHalts c3789M c3789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3789t_closed)⟩
noncomputable def c3790M : Machine 4 := unpackMachine4 537316677
noncomputable def c3790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfce030fff2f3c83f2333bf32f0c833203c403030f0f3c0c340f2
noncomputable def c3790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3790t⟩
theorem c3790t_closed : every (GhostNGram.checkLocal c3790M c3790S 1) c3790t.values = true := by
  decide +kernel
noncomputable def c3790 : VerifiedNonhalting4 := ⟨c3790M,
  GhostNGram.check_neverHalts c3790M c3790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3790t_closed)⟩
noncomputable def c3791M : Machine 4 := unpackMachine4 601316677
noncomputable def c3791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c30c0c0c33f3bff23338003fcc830df0c8f3c00c0c3c03c7cf2
noncomputable def c3791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3791t⟩
theorem c3791t_closed : every (GhostNGram.checkLocal c3791M c3791S 1) c3791t.values = true := by
  decide +kernel
noncomputable def c3791 : VerifiedNonhalting4 := ⟨c3791M,
  GhostNGram.check_neverHalts c3791M c3791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3791t_closed)⟩
noncomputable def c3792M : Machine 4 := unpackMachine4 729316677
noncomputable def c3792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf3f0c8cce03c403030f030d
noncomputable def c3792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3792t⟩
theorem c3792t_closed : every (GhostNGram.checkLocal c3792M c3792S 1) c3792t.values = true := by
  decide +kernel
noncomputable def c3792 : VerifiedNonhalting4 := ⟨c3792M,
  GhostNGram.check_neverHalts c3792M c3792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3792t_closed)⟩
noncomputable def c3793M : Machine 4 := unpackMachine4 1113316677
noncomputable def c3793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc4cf1f3c43f133f3cfc00c0c3cf0f00f1
noncomputable def c3793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccccef33b033fc37c32f03430d3c37c0e
noncomputable def c3793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c3793tl c3793tr
noncomputable def c3793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3793t⟩
theorem c3793tl_closed : every (GhostNGram.checkLocal c3793M c3793S 1) c3793tl.values = true := by
  decide +kernel
theorem c3793tr_closed : every (GhostNGram.checkLocal c3793M c3793S 1) c3793tr.values = true := by
  decide +kernel
theorem c3793t_closed : every (GhostNGram.checkLocal c3793M c3793S 1) c3793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c3793tl c3793tr (by decide +kernel) c3793tl_closed c3793tr_closed
noncomputable def c3793 : VerifiedNonhalting4 := ⟨c3793M,
  GhostNGram.check_neverHalts c3793M c3793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3793t_closed)⟩
noncomputable def c3794M : Machine 4 := unpackMachine4 1177316677
noncomputable def c3794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8cce03cc30d00c0c3c03c7c32
noncomputable def c3794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3794t⟩
theorem c3794t_closed : every (GhostNGram.checkLocal c3794M c3794S 1) c3794t.values = true := by
  decide +kernel
noncomputable def c3794 : VerifiedNonhalting4 := ⟨c3794M,
  GhostNGram.check_neverHalts c3794M c3794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3794t_closed)⟩
noncomputable def c3795M : Machine 4 := unpackMachine4 1241316677
noncomputable def c3795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccce03cc30d00c0c3c03c7c32
noncomputable def c3795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3795t⟩
theorem c3795t_closed : every (GhostNGram.checkLocal c3795M c3795S 1) c3795t.values = true := by
  decide +kernel
noncomputable def c3795 : VerifiedNonhalting4 := ⟨c3795M,
  GhostNGram.check_neverHalts c3795M c3795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3795t_closed)⟩
noncomputable def c3796M : Machine 4 := unpackMachine4 89356677
noncomputable def c3796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce000fff2fccbcf233380f10c34c3c00c03303cf3c32
noncomputable def c3796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3796t⟩
theorem c3796t_closed : every (GhostNGram.checkLocal c3796M c3796S 1) c3796t.values = true := by
  decide +kernel
noncomputable def c3796 : VerifiedNonhalting4 := ⟨c3796M,
  GhostNGram.check_neverHalts c3796M c3796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3796t_closed)⟩
noncomputable def c3797M : Machine 4 := unpackMachine4 217356677
noncomputable def c3797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccce3f383f203cbcf2ffc833200cbc3203c403030f0f3c0c37f32
noncomputable def c3797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3797t⟩
theorem c3797t_closed : every (GhostNGram.checkLocal c3797M c3797S 1) c3797t.values = true := by
  decide +kernel
noncomputable def c3797 : VerifiedNonhalting4 := ⟨c3797M,
  GhostNGram.check_neverHalts c3797M c3797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3797t_closed)⟩
noncomputable def c3798M : Machine 4 := unpackMachine4 409356677
noncomputable def c3798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f38003f3cbff2333830df0c8f3c00c0c3c03c7f32
noncomputable def c3798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3798t⟩
theorem c3798t_closed : every (GhostNGram.checkLocal c3798M c3798S 1) c3798t.values = true := by
  decide +kernel
noncomputable def c3798 : VerifiedNonhalting4 := ⟨c3798M,
  GhostNGram.check_neverHalts c3798M c3798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3798t_closed)⟩
noncomputable def c3799M : Machine 4 := unpackMachine4 473356677
noncomputable def c3799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c4c3c00c0c303cc0f3c
noncomputable def c3799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfce000fff2f0cbf32f3c8cce
noncomputable def c3799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3799tl c3799tr
noncomputable def c3799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3799t⟩
theorem c3799tl_closed : every (GhostNGram.checkLocal c3799M c3799S 1) c3799tl.values = true := by
  decide +kernel
theorem c3799tr_closed : every (GhostNGram.checkLocal c3799M c3799S 1) c3799tr.values = true := by
  decide +kernel
theorem c3799t_closed : every (GhostNGram.checkLocal c3799M c3799S 1) c3799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3799tl c3799tr (by decide +kernel) c3799tl_closed c3799tr_closed
noncomputable def c3799 : VerifiedNonhalting4 := ⟨c3799M,
  GhostNGram.check_neverHalts c3799M c3799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3799t_closed)⟩
noncomputable def c3800M : Machine 4 := unpackMachine4 537356677
noncomputable def c3800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33338fce0fc80f2f3cbff2f0c830d00c8f3c00c0c3c03c7f32
noncomputable def c3800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3800t⟩
theorem c3800t_closed : every (GhostNGram.checkLocal c3800M c3800S 1) c3800t.values = true := by
  decide +kernel
noncomputable def c3800 : VerifiedNonhalting4 := ⟨c3800M,
  GhostNGram.check_neverHalts c3800M c3800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3800t_closed)⟩
noncomputable def c3801M : Machine 4 := unpackMachine4 601356677
noncomputable def c3801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f38003f3cbff2333830df0c8f3c00c0c3c03c7f32
noncomputable def c3801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3801t⟩
theorem c3801t_closed : every (GhostNGram.checkLocal c3801M c3801S 1) c3801t.values = true := by
  decide +kernel
noncomputable def c3801 : VerifiedNonhalting4 := ⟨c3801M,
  GhostNGram.check_neverHalts c3801M c3801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3801t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
