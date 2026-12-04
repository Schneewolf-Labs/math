import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c3680M : Machine 4 := unpackMachine4 856731257
noncomputable def c3680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3f03bc33f0cbcfd30c8332f0f40c130f7c0c00c3c30c004cfd
noncomputable def c3680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3680t⟩
theorem c3680t_closed : every (GhostNGram.checkLocal c3680M c3680S 1) c3680t.values = true := by
  decide +kernel
noncomputable def c3680 : VerifiedNonhalting4 := ⟨c3680M,
  GhostNGram.check_neverHalts c3680M c3680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3680t_closed)⟩
noncomputable def c3681M : Machine 4 := unpackMachine4 856731277
noncomputable def c3681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbc3d33f7cfd03070c100c3c30f030c3d
noncomputable def c3681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333cff320ccb3323ccbc0e
noncomputable def c3681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3681tl c3681tr
noncomputable def c3681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3681t⟩
theorem c3681tl_closed : every (GhostNGram.checkLocal c3681M c3681S 1) c3681tl.values = true := by
  decide +kernel
theorem c3681tr_closed : every (GhostNGram.checkLocal c3681M c3681S 1) c3681tr.values = true := by
  decide +kernel
theorem c3681t_closed : every (GhostNGram.checkLocal c3681M c3681S 1) c3681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3681tl c3681tr (by decide +kernel) c3681tl_closed c3681tr_closed
noncomputable def c3681 : VerifiedNonhalting4 := ⟨c3681M,
  GhostNGram.check_neverHalts c3681M c3681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3681t_closed)⟩
noncomputable def c3682M : Machine 4 := unpackMachine4 856731297
noncomputable def c3682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbc3d33f7cfd03070c100c3c30f030c3d
noncomputable def c3682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3c0cfc3333cff320ccb3323ccbc0e
noncomputable def c3682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3682tl c3682tr
noncomputable def c3682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3682t⟩
theorem c3682tl_closed : every (GhostNGram.checkLocal c3682M c3682S 1) c3682tl.values = true := by
  decide +kernel
theorem c3682tr_closed : every (GhostNGram.checkLocal c3682M c3682S 1) c3682tr.values = true := by
  decide +kernel
theorem c3682t_closed : every (GhostNGram.checkLocal c3682M c3682S 1) c3682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3682tl c3682tr (by decide +kernel) c3682tl_closed c3682tr_closed
noncomputable def c3682 : VerifiedNonhalting4 := ⟨c3682M,
  GhostNGram.check_neverHalts c3682M c3682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3682t_closed)⟩
noncomputable def c3683M : Machine 4 := unpackMachine4 856731337
noncomputable def c3683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e33ccc3d33f43323033c0c00c3c3000300c1
noncomputable def c3683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3683t⟩
theorem c3683t_closed : every (GhostNGram.checkLocal c3683M c3683S 1) c3683t.values = true := by
  decide +kernel
noncomputable def c3683 : VerifiedNonhalting4 := ⟨c3683M,
  GhostNGram.check_neverHalts c3683M c3683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3683t_closed)⟩
noncomputable def c3684M : Machine 4 := unpackMachine4 856731357
noncomputable def c3684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf333f4332f0380c100c3c30f030c3d
noncomputable def c3684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3684t⟩
theorem c3684t_closed : every (GhostNGram.checkLocal c3684M c3684S 1) c3684t.values = true := by
  decide +kernel
noncomputable def c3684 : VerifiedNonhalting4 := ⟨c3684M,
  GhostNGram.check_neverHalts c3684M c3684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3684t_closed)⟩
noncomputable def c3685M : Machine 4 := unpackMachine4 856731377
noncomputable def c3685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f40c100f4c3d3033c0c00c0c30f0c0001
noncomputable def c3685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfc0e30cfc330cc800ef3f4032f0c8c0e
noncomputable def c3685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3685tl c3685tr
noncomputable def c3685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3685t⟩
theorem c3685tl_closed : every (GhostNGram.checkLocal c3685M c3685S 1) c3685tl.values = true := by
  decide +kernel
theorem c3685tr_closed : every (GhostNGram.checkLocal c3685M c3685S 1) c3685tr.values = true := by
  decide +kernel
theorem c3685t_closed : every (GhostNGram.checkLocal c3685M c3685S 1) c3685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3685tl c3685tr (by decide +kernel) c3685tl_closed c3685tr_closed
noncomputable def c3685 : VerifiedNonhalting4 := ⟨c3685M,
  GhostNGram.check_neverHalts c3685M c3685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3685t_closed)⟩
noncomputable def c3686M : Machine 4 := unpackMachine4 856731437
noncomputable def c3686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e33cccfdf3f43320304c3d00c3c30f0f3c3d
noncomputable def c3686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3686t⟩
theorem c3686t_closed : every (GhostNGram.checkLocal c3686M c3686S 1) c3686t.values = true := by
  decide +kernel
noncomputable def c3686 : VerifiedNonhalting4 := ⟨c3686M,
  GhostNGram.check_neverHalts c3686M c3686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3686t_closed)⟩
noncomputable def c3687M : Machine 4 := unpackMachine4 856731457
noncomputable def c3687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf7c010304c3c00c0c30f0c3c3c
noncomputable def c3687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc0ef03bcfdf0f40fd33f4332
noncomputable def c3687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3687tl c3687tr
noncomputable def c3687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3687t⟩
theorem c3687tl_closed : every (GhostNGram.checkLocal c3687M c3687S 1) c3687tl.values = true := by
  decide +kernel
theorem c3687tr_closed : every (GhostNGram.checkLocal c3687M c3687S 1) c3687tr.values = true := by
  decide +kernel
theorem c3687t_closed : every (GhostNGram.checkLocal c3687M c3687S 1) c3687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3687tl c3687tr (by decide +kernel) c3687tl_closed c3687tr_closed
noncomputable def c3687 : VerifiedNonhalting4 := ⟨c3687M,
  GhostNGram.check_neverHalts c3687M c3687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3687t_closed)⟩
noncomputable def c3688M : Machine 4 := unpackMachine4 856731477
noncomputable def c3688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cc332f3f7c32f038c3df0f7c3c00c3c300304cfd
noncomputable def c3688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3688t⟩
theorem c3688t_closed : every (GhostNGram.checkLocal c3688M c3688S 1) c3688t.values = true := by
  decide +kernel
noncomputable def c3688 : VerifiedNonhalting4 := ⟨c3688M,
  GhostNGram.check_neverHalts c3688M c3688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3688t_closed)⟩
noncomputable def c3689M : Machine 4 := unpackMachine4 856731497
noncomputable def c3689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cc332f3f7c32f038c3df0f7c3c00c3c300304cfd
noncomputable def c3689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3689t⟩
theorem c3689t_closed : every (GhostNGram.checkLocal c3689M c3689S 1) c3689t.values = true := by
  decide +kernel
noncomputable def c3689 : VerifiedNonhalting4 := ⟨c3689M,
  GhostNGram.check_neverHalts c3689M c3689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3689t_closed)⟩
noncomputable def c3690M : Machine 4 := unpackMachine4 856731537
noncomputable def c3690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc0fc3ff000c3c30f3c3c3c
noncomputable def c3690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcfc0ef33bfce33f4ffd0f04c3d3cf4332
noncomputable def c3690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3690tl c3690tr
noncomputable def c3690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3690t⟩
theorem c3690tl_closed : every (GhostNGram.checkLocal c3690M c3690S 1) c3690tl.values = true := by
  decide +kernel
theorem c3690tr_closed : every (GhostNGram.checkLocal c3690M c3690S 1) c3690tr.values = true := by
  decide +kernel
theorem c3690t_closed : every (GhostNGram.checkLocal c3690M c3690S 1) c3690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3690tl c3690tr (by decide +kernel) c3690tl_closed c3690tr_closed
noncomputable def c3690 : VerifiedNonhalting4 := ⟨c3690M,
  GhostNGram.check_neverHalts c3690M c3690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3690t_closed)⟩
noncomputable def c3691M : Machine 4 := unpackMachine4 856731557
noncomputable def c3691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf333f4332f0380c100c3c30f0f0c3d
noncomputable def c3691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3691t⟩
theorem c3691t_closed : every (GhostNGram.checkLocal c3691M c3691S 1) c3691t.values = true := by
  decide +kernel
noncomputable def c3691 : VerifiedNonhalting4 := ⟨c3691M,
  GhostNGram.check_neverHalts c3691M c3691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3691t_closed)⟩
noncomputable def c3692M : Machine 4 := unpackMachine4 856739217
noncomputable def c3692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f403d30f7c0100c000130040c1
noncomputable def c3692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc33f0ccc0ef0c8332003bc0e
noncomputable def c3692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3692tl c3692tr
noncomputable def c3692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3692t⟩
theorem c3692tl_closed : every (GhostNGram.checkLocal c3692M c3692S 1) c3692tl.values = true := by
  decide +kernel
theorem c3692tr_closed : every (GhostNGram.checkLocal c3692M c3692S 1) c3692tr.values = true := by
  decide +kernel
theorem c3692t_closed : every (GhostNGram.checkLocal c3692M c3692S 1) c3692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3692tl c3692tr (by decide +kernel) c3692tl_closed c3692tr_closed
noncomputable def c3692 : VerifiedNonhalting4 := ⟨c3692M,
  GhostNGram.check_neverHalts c3692M c3692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3692t_closed)⟩
noncomputable def c3693M : Machine 4 := unpackMachine4 856747217
noncomputable def c3693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30ccbc0ef0cfc3d00c00c130f7c32
noncomputable def c3693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3693t⟩
theorem c3693t_closed : every (GhostNGram.checkLocal c3693M c3693S 1) c3693t.values = true := by
  decide +kernel
noncomputable def c3693 : VerifiedNonhalting4 := ⟨c3693M,
  GhostNGram.check_neverHalts c3693M c3693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3693t_closed)⟩
noncomputable def c3694M : Machine 4 := unpackMachine4 856755217
noncomputable def c3694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30ccbc0ef0cfc3d00c00c130f7c32
noncomputable def c3694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3694t⟩
theorem c3694t_closed : every (GhostNGram.checkLocal c3694M c3694S 1) c3694t.values = true := by
  decide +kernel
noncomputable def c3694 : VerifiedNonhalting4 := ⟨c3694M,
  GhostNGram.check_neverHalts c3694M c3694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3694t_closed)⟩
noncomputable def c3695M : Machine 4 := unpackMachine4 856771237
noncomputable def c3695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc332f0380c100c000c0330c3d
noncomputable def c3695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3695t⟩
theorem c3695t_closed : every (GhostNGram.checkLocal c3695M c3695S 1) c3695t.values = true := by
  decide +kernel
noncomputable def c3695 : VerifiedNonhalting4 := ⟨c3695M,
  GhostNGram.check_neverHalts c3695M c3695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3695t_closed)⟩
noncomputable def c3696M : Machine 4 := unpackMachine4 856771257
noncomputable def c3696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcffce33cff0e0ccbc0ef33833d00f4c3d030403003c00cc0f04f3d
noncomputable def c3696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3696t⟩
theorem c3696t_closed : every (GhostNGram.checkLocal c3696M c3696S 1) c3696t.values = true := by
  decide +kernel
noncomputable def c3696 : VerifiedNonhalting4 := ⟨c3696M,
  GhostNGram.check_neverHalts c3696M c3696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3696t_closed)⟩
noncomputable def c3697M : Machine 4 := unpackMachine4 856771277
noncomputable def c3697t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0cc30f33c03803320003830333c0c8303d000c80001000c000cc00307f032
noncomputable def c3697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c3697t⟩
theorem c3697t_closed : every (GhostNGram.checkLocal c3697M c3697S 2) c3697t.values = true := by
  decide +kernel
noncomputable def c3697 : VerifiedNonhalting4 := ⟨c3697M,
  GhostNGram.check_neverHalts c3697M c3697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3697t_closed)⟩
noncomputable def c3698M : Machine 4 := unpackMachine4 856771337
noncomputable def c3698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30ccbc0efc380c100c03300330c3d
noncomputable def c3698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3698t⟩
theorem c3698t_closed : every (GhostNGram.checkLocal c3698M c3698S 1) c3698t.values = true := by
  decide +kernel
noncomputable def c3698 : VerifiedNonhalting4 := ⟨c3698M,
  GhostNGram.check_neverHalts c3698M c3698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3698t_closed)⟩
noncomputable def c3699M : Machine 4 := unpackMachine4 856771377
noncomputable def c3699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30ccbc0e03040300330c3d
noncomputable def c3699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3699t⟩
theorem c3699t_closed : every (GhostNGram.checkLocal c3699M c3699S 1) c3699t.values = true := by
  decide +kernel
noncomputable def c3699 : VerifiedNonhalting4 := ⟨c3699M,
  GhostNGram.check_neverHalts c3699M c3699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3699t_closed)⟩
noncomputable def c3700M : Machine 4 := unpackMachine4 856771437
noncomputable def c3700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c3700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc332f038cfd0304c3df0f7cfd
noncomputable def c3700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3700tl c3700tr
noncomputable def c3700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3700t⟩
theorem c3700tl_closed : every (GhostNGram.checkLocal c3700M c3700S 1) c3700tl.values = true := by
  decide +kernel
theorem c3700tr_closed : every (GhostNGram.checkLocal c3700M c3700S 1) c3700tr.values = true := by
  decide +kernel
theorem c3700t_closed : every (GhostNGram.checkLocal c3700M c3700S 1) c3700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3700tl c3700tr (by decide +kernel) c3700tl_closed c3700tr_closed
noncomputable def c3700 : VerifiedNonhalting4 := ⟨c3700M,
  GhostNGram.check_neverHalts c3700M c3700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3700t_closed)⟩
noncomputable def c3701M : Machine 4 := unpackMachine4 856771457
noncomputable def c3701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30ccbc0e030403003f0c3d
noncomputable def c3701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3701t⟩
theorem c3701t_closed : every (GhostNGram.checkLocal c3701M c3701S 1) c3701t.values = true := by
  decide +kernel
noncomputable def c3701 : VerifiedNonhalting4 := ⟨c3701M,
  GhostNGram.check_neverHalts c3701M c3701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3701t_closed)⟩
noncomputable def c3702M : Machine 4 := unpackMachine4 856771477
noncomputable def c3702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf403d30f40c100c00f003f03c1
noncomputable def c3702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcffce33cff0e303bc0e3c3bcce
noncomputable def c3702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3702tl c3702tr
noncomputable def c3702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3702t⟩
theorem c3702tl_closed : every (GhostNGram.checkLocal c3702M c3702S 1) c3702tl.values = true := by
  decide +kernel
theorem c3702tr_closed : every (GhostNGram.checkLocal c3702M c3702S 1) c3702tr.values = true := by
  decide +kernel
theorem c3702t_closed : every (GhostNGram.checkLocal c3702M c3702S 1) c3702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3702tl c3702tr (by decide +kernel) c3702tl_closed c3702tr_closed
noncomputable def c3702 : VerifiedNonhalting4 := ⟨c3702M,
  GhostNGram.check_neverHalts c3702M c3702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3702t_closed)⟩
noncomputable def c3703M : Machine 4 := unpackMachine4 856771537
noncomputable def c3703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3f33bc0efc3bfce3cf43c130f40fc00c03f00304332
noncomputable def c3703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3703t⟩
theorem c3703t_closed : every (GhostNGram.checkLocal c3703M c3703S 1) c3703t.values = true := by
  decide +kernel
noncomputable def c3703 : VerifiedNonhalting4 := ⟨c3703M,
  GhostNGram.check_neverHalts c3703M c3703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3703t_closed)⟩
noncomputable def c3704M : Machine 4 := unpackMachine4 856771557
noncomputable def c3704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcfccef03bf0eff38c3d3cf40c100c00fc0f04332
noncomputable def c3704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3704t⟩
theorem c3704t_closed : every (GhostNGram.checkLocal c3704M c3704S 1) c3704t.values = true := by
  decide +kernel
noncomputable def c3704 : VerifiedNonhalting4 := ⟨c3704M,
  GhostNGram.check_neverHalts c3704M c3704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3704t_closed)⟩
noncomputable def c3705M : Machine 4 := unpackMachine4 856771597
noncomputable def c3705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33230f433d3cf40c100c00f003f03c1
noncomputable def c3705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fccfcefc38ccef33bfce
noncomputable def c3705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3705tl c3705tr
noncomputable def c3705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3705t⟩
theorem c3705tl_closed : every (GhostNGram.checkLocal c3705M c3705S 1) c3705tl.values = true := by
  decide +kernel
theorem c3705tr_closed : every (GhostNGram.checkLocal c3705M c3705S 1) c3705tr.values = true := by
  decide +kernel
theorem c3705t_closed : every (GhostNGram.checkLocal c3705M c3705S 1) c3705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3705tl c3705tr (by decide +kernel) c3705tl_closed c3705tr_closed
noncomputable def c3705 : VerifiedNonhalting4 := ⟨c3705M,
  GhostNGram.check_neverHalts c3705M c3705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3705t_closed)⟩
noncomputable def c3706M : Machine 4 := unpackMachine4 856779217
noncomputable def c3706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcfccef03bf0eff38f3d03f43c100c00c130f4332
noncomputable def c3706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3706t⟩
theorem c3706t_closed : every (GhostNGram.checkLocal c3706M c3706S 1) c3706t.values = true := by
  decide +kernel
noncomputable def c3706 : VerifiedNonhalting4 := ⟨c3706M,
  GhostNGram.check_neverHalts c3706M c3706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3706t_closed)⟩
noncomputable def c3707M : Machine 4 := unpackMachine4 2136787217
noncomputable def c3707tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ae71b46cc40000064382000e0022ab4003c6ceaad3ae60046cc4000000320100008ab880573602368b80000000060173600008a05cd968da2e00003aae201
noncomputable def c3707tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ae6002195ceb9c6ce657000e000d64c003a2ae593000eeab964c075d9d59ba01d608d9d3800059d571e01d60001038000011571e01d604566e8075da3674e
noncomputable def c3707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89932674) c3707tl c3707tr
noncomputable def c3707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb46c08dacea81158da200463673aae455c00200018000), (unpackWindows 4 3 5 0x3ae603ac0038000), c3707t⟩
theorem c3707tl_closed : every (GhostNGram.checkLocal c3707M c3707S 2) c3707tl.values = true := by
  decide +kernel
theorem c3707tr_closed : every (GhostNGram.checkLocal c3707M c3707S 2) c3707tr.values = true := by
  decide +kernel
theorem c3707t_closed : every (GhostNGram.checkLocal c3707M c3707S 2) c3707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89932674) c3707tl c3707tr (by decide +kernel) c3707tl_closed c3707tr_closed
noncomputable def c3707 : VerifiedNonhalting4 := ⟨c3707M,
  GhostNGram.check_neverHalts c3707M c3707S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3707t_closed)⟩
noncomputable def c3708M : Machine 4 := unpackMachine4 14936787217
noncomputable def c3708tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ae71bc6ed40000064382000e0022ab4003c6eeaad3ae60046ed4000000320100008ab880573682378b80000000060173680008a05cdb78de2e00003aae201
noncomputable def c3708tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ae60021b5ceb9c6ee6d7000e000d64c003a2ae593000eeab964c075ddd59ba01d608ddd380005dd571e01d60001038000011571e01d604566e8075de3774e
noncomputable def c3708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89932674) c3708tl c3708tr
noncomputable def c3708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xbc6e08deeea81158de200463773aae455c00200018000), (unpackWindows 4 3 5 0x3ae603ac0038000), c3708t⟩
theorem c3708tl_closed : every (GhostNGram.checkLocal c3708M c3708S 2) c3708tl.values = true := by
  decide +kernel
theorem c3708tr_closed : every (GhostNGram.checkLocal c3708M c3708S 2) c3708tr.values = true := by
  decide +kernel
theorem c3708t_closed : every (GhostNGram.checkLocal c3708M c3708S 2) c3708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89932674) c3708tl c3708tr (by decide +kernel) c3708tl_closed c3708tr_closed
noncomputable def c3708 : VerifiedNonhalting4 := ⟨c3708M,
  GhostNGram.check_neverHalts c3708M c3708S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3708t_closed)⟩
noncomputable def c3709M : Machine 4 := unpackMachine4 8536795217
noncomputable def c3709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff03bf0e33ccc3d00c03300304332
noncomputable def c3709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3709t⟩
theorem c3709t_closed : every (GhostNGram.checkLocal c3709M c3709S 1) c3709t.values = true := by
  decide +kernel
noncomputable def c3709 : VerifiedNonhalting4 := ⟨c3709M,
  GhostNGram.check_neverHalts c3709M c3709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3709t_closed)⟩
noncomputable def c3710M : Machine 4 := unpackMachine4 21336795217
noncomputable def c3710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc0ffff3bf0ef338cf30cc8c3d3cf40c100c03f00f07c0e
noncomputable def c3710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3710t⟩
theorem c3710t_closed : every (GhostNGram.checkLocal c3710M c3710S 1) c3710t.values = true := by
  decide +kernel
noncomputable def c3710 : VerifiedNonhalting4 := ⟨c3710M,
  GhostNGram.check_neverHalts c3710M c3710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3710t_closed)⟩
noncomputable def c3711M : Machine 4 := unpackMachine4 859843217
noncomputable def c3711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333ccc0ef038c33f0c833200c00c100c800e
noncomputable def c3711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3711t⟩
theorem c3711t_closed : every (GhostNGram.checkLocal c3711M c3711S 1) c3711t.values = true := by
  decide +kernel
noncomputable def c3711 : VerifiedNonhalting4 := ⟨c3711M,
  GhostNGram.check_neverHalts c3711M c3711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3711t_closed)⟩
noncomputable def c3712M : Machine 4 := unpackMachine4 2143043217
noncomputable def c3712tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00e00cc833320f304f0c103304fcc100304c330f0cc3c030000c0c03000cc030c1
noncomputable def c3712tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03cfc0f3c03cfcf30c03c0c0f3c3cc0c330c3ccf30e00c38330efcc383cf3
noncomputable def c3712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c3712tl c3712tr
noncomputable def c3712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c3712t⟩
theorem c3712tl_closed : every (GhostNGram.checkLocal c3712M c3712S 2) c3712tl.values = true := by
  decide +kernel
theorem c3712tr_closed : every (GhostNGram.checkLocal c3712M c3712S 2) c3712tr.values = true := by
  decide +kernel
theorem c3712t_closed : every (GhostNGram.checkLocal c3712M c3712S 2) c3712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c3712tl c3712tr (by decide +kernel) c3712tl_closed c3712tr_closed
noncomputable def c3712 : VerifiedNonhalting4 := ⟨c3712M,
  GhostNGram.check_neverHalts c3712M c3712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3712t_closed)⟩
noncomputable def c3713M : Machine 4 := unpackMachine4 3423043217
noncomputable def c3713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fc0ef0cccf330cbc3200c30010304332
noncomputable def c3713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3713t⟩
theorem c3713t_closed : every (GhostNGram.checkLocal c3713M c3713S 1) c3713t.values = true := by
  decide +kernel
noncomputable def c3713 : VerifiedNonhalting4 := ⟨c3713M,
  GhostNGram.check_neverHalts c3713M c3713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3713t_closed)⟩
noncomputable def c3714M : Machine 4 := unpackMachine4 8543043237
noncomputable def c3714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0ff038cf303040300030332
noncomputable def c3714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3714t⟩
theorem c3714t_closed : every (GhostNGram.checkLocal c3714M c3714S 1) c3714t.values = true := by
  decide +kernel
noncomputable def c3714 : VerifiedNonhalting4 := ⟨c3714M,
  GhostNGram.check_neverHalts c3714M c3714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3714t_closed)⟩
noncomputable def c3715M : Machine 4 := unpackMachine4 8543043257
noncomputable def c3715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcb0010307c0c00c000c3030001
noncomputable def c3715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3303cc33f0c8332f03bc33
noncomputable def c3715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3715tl c3715tr
noncomputable def c3715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3715t⟩
theorem c3715tl_closed : every (GhostNGram.checkLocal c3715M c3715S 1) c3715tl.values = true := by
  decide +kernel
theorem c3715tr_closed : every (GhostNGram.checkLocal c3715M c3715S 1) c3715tr.values = true := by
  decide +kernel
theorem c3715t_closed : every (GhostNGram.checkLocal c3715M c3715S 1) c3715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3715tl c3715tr (by decide +kernel) c3715tl_closed c3715tr_closed
noncomputable def c3715 : VerifiedNonhalting4 := ⟨c3715M,
  GhostNGram.check_neverHalts c3715M c3715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3715t_closed)⟩
noncomputable def c3716M : Machine 4 := unpackMachine4 8543043277
noncomputable def c3716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cb0c100cb0323033c0c00c000cc0300c1
noncomputable def c3716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf3f3ccc0ff038c33ccc8f32fccbc33
noncomputable def c3716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3716tl c3716tr
noncomputable def c3716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3716t⟩
theorem c3716tl_closed : every (GhostNGram.checkLocal c3716M c3716S 1) c3716tl.values = true := by
  decide +kernel
theorem c3716tr_closed : every (GhostNGram.checkLocal c3716M c3716S 1) c3716tr.values = true := by
  decide +kernel
theorem c3716t_closed : every (GhostNGram.checkLocal c3716M c3716S 1) c3716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3716tl c3716tr (by decide +kernel) c3716tl_closed c3716tr_closed
noncomputable def c3716 : VerifiedNonhalting4 := ⟨c3716M,
  GhostNGram.check_neverHalts c3716M c3716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3716t_closed)⟩
noncomputable def c3717M : Machine 4 := unpackMachine4 8543043297
noncomputable def c3717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb0c130cbc323033c0c00c000cc0300c1
noncomputable def c3717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf3f3ccc0f00cf0333ccbf32f03bc33
noncomputable def c3717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3717tl c3717tr
noncomputable def c3717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3717t⟩
theorem c3717tl_closed : every (GhostNGram.checkLocal c3717M c3717S 1) c3717tl.values = true := by
  decide +kernel
theorem c3717tr_closed : every (GhostNGram.checkLocal c3717M c3717S 1) c3717tr.values = true := by
  decide +kernel
theorem c3717t_closed : every (GhostNGram.checkLocal c3717M c3717S 1) c3717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3717tl c3717tr (by decide +kernel) c3717tl_closed c3717tr_closed
noncomputable def c3717 : VerifiedNonhalting4 := ⟨c3717M,
  GhostNGram.check_neverHalts c3717M c3717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3717t_closed)⟩
noncomputable def c3718M : Machine 4 := unpackMachine4 8543043337
noncomputable def c3718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0ff038cf303040300030332
noncomputable def c3718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3718t⟩
theorem c3718t_closed : every (GhostNGram.checkLocal c3718M c3718S 1) c3718t.values = true := by
  decide +kernel
noncomputable def c3718 : VerifiedNonhalting4 := ⟨c3718M,
  GhostNGram.check_neverHalts c3718M c3718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3718t_closed)⟩
noncomputable def c3719M : Machine 4 := unpackMachine4 8543043357
noncomputable def c3719t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f30c03c303300cc8f00efc0cc00323c0c80001000c0000c00307f032
noncomputable def c3719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c3719t⟩
theorem c3719t_closed : every (GhostNGram.checkLocal c3719M c3719S 2) c3719t.values = true := by
  decide +kernel
noncomputable def c3719 : VerifiedNonhalting4 := ⟨c3719M,
  GhostNGram.check_neverHalts c3719M c3719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3719t_closed)⟩
noncomputable def c3720M : Machine 4 := unpackMachine4 8543043377
noncomputable def c3720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33200c8c32f0cbc0c00c000c30300c1
noncomputable def c3720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cc00f303cc33303bc0e00cfc33
noncomputable def c3720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c3720tl c3720tr
noncomputable def c3720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3720t⟩
theorem c3720tl_closed : every (GhostNGram.checkLocal c3720M c3720S 1) c3720tl.values = true := by
  decide +kernel
theorem c3720tr_closed : every (GhostNGram.checkLocal c3720M c3720S 1) c3720tr.values = true := by
  decide +kernel
theorem c3720t_closed : every (GhostNGram.checkLocal c3720M c3720S 1) c3720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c3720tl c3720tr (by decide +kernel) c3720tl_closed c3720tr_closed
noncomputable def c3720 : VerifiedNonhalting4 := ⟨c3720M,
  GhostNGram.check_neverHalts c3720M c3720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3720t_closed)⟩
noncomputable def c3721M : Machine 4 := unpackMachine4 8543043397
noncomputable def c3721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0ff0cfc0e00cccf3f0c80c130c8c0c00c000cf030332
noncomputable def c3721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3721t⟩
theorem c3721t_closed : every (GhostNGram.checkLocal c3721M c3721S 1) c3721t.values = true := by
  decide +kernel
noncomputable def c3721 : VerifiedNonhalting4 := ⟨c3721M,
  GhostNGram.check_neverHalts c3721M c3721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3721t_closed)⟩
noncomputable def c3722M : Machine 4 := unpackMachine4 8543043457
noncomputable def c3722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f0040c130cbc3c00c003c30f0c01
noncomputable def c3722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cc00f303c0330038c0ef03bc33
noncomputable def c3722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3722tl c3722tr
noncomputable def c3722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3722t⟩
theorem c3722tl_closed : every (GhostNGram.checkLocal c3722M c3722S 1) c3722tl.values = true := by
  decide +kernel
theorem c3722tr_closed : every (GhostNGram.checkLocal c3722M c3722S 1) c3722tr.values = true := by
  decide +kernel
theorem c3722t_closed : every (GhostNGram.checkLocal c3722M c3722S 1) c3722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3722tl c3722tr (by decide +kernel) c3722tl_closed c3722tr_closed
noncomputable def c3722 : VerifiedNonhalting4 := ⟨c3722M,
  GhostNGram.check_neverHalts c3722M c3722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3722t_closed)⟩
noncomputable def c3723M : Machine 4 := unpackMachine4 8543043477
noncomputable def c3723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc330ccbc0e33cc0c130c8c3c00c003cf0f3c32
noncomputable def c3723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3723t⟩
theorem c3723t_closed : every (GhostNGram.checkLocal c3723M c3723S 1) c3723t.values = true := by
  decide +kernel
noncomputable def c3723 : VerifiedNonhalting4 := ⟨c3723M,
  GhostNGram.check_neverHalts c3723M c3723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3723t_closed)⟩
noncomputable def c3724M : Machine 4 := unpackMachine4 8543043497
noncomputable def c3724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc33f038c3333cc0c1f0c8c3c00c003cf0f0332
noncomputable def c3724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3724t⟩
theorem c3724t_closed : every (GhostNGram.checkLocal c3724M c3724S 1) c3724t.values = true := by
  decide +kernel
noncomputable def c3724 : VerifiedNonhalting4 := ⟨c3724M,
  GhostNGram.check_neverHalts c3724M c3724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3724t_closed)⟩
noncomputable def c3725M : Machine 4 := unpackMachine4 8543043537
noncomputable def c3725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f33cfcceff38ff3f0383c10cc803c00c00f00307f0e
noncomputable def c3725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3725t⟩
theorem c3725t_closed : every (GhostNGram.checkLocal c3725M c3725S 1) c3725t.values = true := by
  decide +kernel
noncomputable def c3725 : VerifiedNonhalting4 := ⟨c3725M,
  GhostNGram.check_neverHalts c3725M c3725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3725t_closed)⟩
noncomputable def c3726M : Machine 4 := unpackMachine4 8543043557
noncomputable def c3726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0ff038cf3030403000f0332
noncomputable def c3726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3726t⟩
theorem c3726t_closed : every (GhostNGram.checkLocal c3726M c3726S 1) c3726t.values = true := by
  decide +kernel
noncomputable def c3726 : VerifiedNonhalting4 := ⟨c3726M,
  GhostNGram.check_neverHalts c3726M c3726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3726t_closed)⟩
noncomputable def c3727M : Machine 4 := unpackMachine4 8543043577
noncomputable def c3727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc0e33cc33200c003c03040f2
noncomputable def c3727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3727t⟩
theorem c3727t_closed : every (GhostNGram.checkLocal c3727M c3727S 1) c3727t.values = true := by
  decide +kernel
noncomputable def c3727 : VerifiedNonhalting4 := ⟨c3727M,
  GhostNGram.check_neverHalts c3727M c3727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3727t_closed)⟩
noncomputable def c3728M : Machine 4 := unpackMachine4 8543043597
noncomputable def c3728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f333cc00f0cc8c0e00c003c0307c0e
noncomputable def c3728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3728t⟩
theorem c3728t_closed : every (GhostNGram.checkLocal c3728M c3728S 1) c3728t.values = true := by
  decide +kernel
noncomputable def c3728 : VerifiedNonhalting4 := ⟨c3728M,
  GhostNGram.check_neverHalts c3728M c3728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3728t_closed)⟩
noncomputable def c3729M : Machine 4 := unpackMachine4 9823091217
noncomputable def c3729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0ff038cf300340300304332
noncomputable def c3729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3729t⟩
theorem c3729t_closed : every (GhostNGram.checkLocal c3729M c3729S 1) c3729t.values = true := by
  decide +kernel
noncomputable def c3729 : VerifiedNonhalting4 := ⟨c3729M,
  GhostNGram.check_neverHalts c3729M c3729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3729t_closed)⟩
noncomputable def c3730M : Machine 4 := unpackMachine4 9823171217
noncomputable def c3730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f33cfcceff38ff3f03803d0cc80c100c00f00f07f0e
noncomputable def c3730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3730t⟩
theorem c3730t_closed : every (GhostNGram.checkLocal c3730M c3730S 1) c3730t.values = true := by
  decide +kernel
noncomputable def c3730 : VerifiedNonhalting4 := ⟨c3730M,
  GhostNGram.check_neverHalts c3730M c3730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3730t_closed)⟩
noncomputable def c3731M : Machine 4 := unpackMachine4 14943059217
noncomputable def c3731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032f0c8ccdf33403203070c100c3c30000700d
noncomputable def c3731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf3f3ccc3ff038c33ccc8f32fccbc33
noncomputable def c3731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3731tl c3731tr
noncomputable def c3731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3731t⟩
theorem c3731tl_closed : every (GhostNGram.checkLocal c3731M c3731S 1) c3731tl.values = true := by
  decide +kernel
theorem c3731tr_closed : every (GhostNGram.checkLocal c3731M c3731S 1) c3731tr.values = true := by
  decide +kernel
theorem c3731t_closed : every (GhostNGram.checkLocal c3731M c3731S 1) c3731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3731tl c3731tr (by decide +kernel) c3731tl_closed c3731tr_closed
noncomputable def c3731 : VerifiedNonhalting4 := ⟨c3731M,
  GhostNGram.check_neverHalts c3731M c3731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3731t_closed)⟩
noncomputable def c3732M : Machine 4 := unpackMachine4 14943067217
noncomputable def c3732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff0cfc0e30cccf30ccbccdf0c80c100c3c30333700e
noncomputable def c3732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3732t⟩
theorem c3732t_closed : every (GhostNGram.checkLocal c3732M c3732S 1) c3732t.values = true := by
  decide +kernel
noncomputable def c3732 : VerifiedNonhalting4 := ⟨c3732M,
  GhostNGram.check_neverHalts c3732M c3732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3732t_closed)⟩
noncomputable def c3733M : Machine 4 := unpackMachine4 14943075217
noncomputable def c3733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb0cd3337ccd03070c100c0c30f0c00cd
noncomputable def c3733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00ff03f30fccf33ccbf32f03bcf3
noncomputable def c3733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3733tl c3733tr
noncomputable def c3733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3733t⟩
theorem c3733tl_closed : every (GhostNGram.checkLocal c3733M c3733S 1) c3733tl.values = true := by
  decide +kernel
theorem c3733tr_closed : every (GhostNGram.checkLocal c3733M c3733S 1) c3733tr.values = true := by
  decide +kernel
theorem c3733t_closed : every (GhostNGram.checkLocal c3733M c3733S 1) c3733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3733tl c3733tr (by decide +kernel) c3733tl_closed c3733tr_closed
noncomputable def c3733 : VerifiedNonhalting4 := ⟨c3733M,
  GhostNGram.check_neverHalts c3733M c3733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3733t_closed)⟩
noncomputable def c3734M : Machine 4 := unpackMachine4 14943099217
noncomputable def c3734tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3cf10a2d01d748520d4000027881d00014852074000621481d000f0a428b4000000320100010a408056db80009a00000000060007b80009a07b6e00026800004f10201
noncomputable def c3734tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38013c5d3ada004f174eb6cf10a3d3adb0a428f5af6c290a3d6bdb3c428f407582788355b5e09e20d56d7e2148357b5f48520d4075e2148357b5f88520d5ed78278835
noncomputable def c3734tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569762396213) c3734tll c3734tlr
noncomputable def c3734trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16d782786c27b5e09e1b09ed7e2146c201d78851b096d7e2146c201d609e1b08075d2146c25b5f4851b08000620438200000190e08000520438201d60001039ed7d2146c2
noncomputable def c3734trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xeb680137e36bda004df8ceb6cf107d33adb0a41f4daf6c2907d36bdb3c41f4c0038008baf3ada0022efc003c2905937b5e00011380038003593000f3c4164daf68008bbf
noncomputable def c3734tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569676330062) c3734trl c3734trr
noncomputable def c3734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1852875816029) c3734tl c3734tr
noncomputable def c3734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x4f1885290a00139e210a400018000), (unpackWindows 7 3 5 0xf6bd6d7b5ed3ada03ac0038000), c3734t⟩
theorem c3734tll_closed : every (GhostNGram.checkLocal c3734M c3734S 2) c3734tll.values = true := by
  decide +kernel
theorem c3734tlr_closed : every (GhostNGram.checkLocal c3734M c3734S 2) c3734tlr.values = true := by
  decide +kernel
theorem c3734tl_closed : every (GhostNGram.checkLocal c3734M c3734S 2) c3734tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569762396213) c3734tll c3734tlr (by decide +kernel) c3734tll_closed c3734tlr_closed
theorem c3734trl_closed : every (GhostNGram.checkLocal c3734M c3734S 2) c3734trl.values = true := by
  decide +kernel
theorem c3734trr_closed : every (GhostNGram.checkLocal c3734M c3734S 2) c3734trr.values = true := by
  decide +kernel
theorem c3734tr_closed : every (GhostNGram.checkLocal c3734M c3734S 2) c3734tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569676330062) c3734trl c3734trr (by decide +kernel) c3734trl_closed c3734trr_closed
theorem c3734t_closed : every (GhostNGram.checkLocal c3734M c3734S 2) c3734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1852875816029) c3734tl c3734tr (by decide +kernel) c3734tl_closed c3734tr_closed
noncomputable def c3734 : VerifiedNonhalting4 := ⟨c3734M,
  GhostNGram.check_neverHalts c3734M c3734S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3734t_closed)⟩
noncomputable def c3735M : Machine 4 := unpackMachine4 14943107217
noncomputable def c3735tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00e00cc833320f334f0cd03334fccd00304f330fccc3f030000c0f0300ccc030cd
noncomputable def c3735tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fcfc3f3c0fcfcf30c0fc0c3f3c3cc0c330c3ccf30e00c38330efcc383cf3
noncomputable def c3735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c3735tl c3735tr
noncomputable def c3735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c3735t⟩
theorem c3735tl_closed : every (GhostNGram.checkLocal c3735M c3735S 2) c3735tl.values = true := by
  decide +kernel
theorem c3735tr_closed : every (GhostNGram.checkLocal c3735M c3735S 2) c3735tr.values = true := by
  decide +kernel
theorem c3735t_closed : every (GhostNGram.checkLocal c3735M c3735S 2) c3735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c3735tl c3735tr (by decide +kernel) c3735tl_closed c3735tr_closed
noncomputable def c3735 : VerifiedNonhalting4 := ⟨c3735M,
  GhostNGram.check_neverHalts c3735M c3735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3735t_closed)⟩
noncomputable def c3736M : Machine 4 := unpackMachine4 14943139217
noncomputable def c3736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f7c0100c0c30f0c00c1
noncomputable def c3736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30ffc0ef3f43323038cf3
noncomputable def c3736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3736tl c3736tr
noncomputable def c3736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3736t⟩
theorem c3736tl_closed : every (GhostNGram.checkLocal c3736M c3736S 1) c3736tl.values = true := by
  decide +kernel
theorem c3736tr_closed : every (GhostNGram.checkLocal c3736M c3736S 1) c3736tr.values = true := by
  decide +kernel
theorem c3736t_closed : every (GhostNGram.checkLocal c3736M c3736S 1) c3736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3736tl c3736tr (by decide +kernel) c3736tl_closed c3736tr_closed
noncomputable def c3736 : VerifiedNonhalting4 := ⟨c3736M,
  GhostNGram.check_neverHalts c3736M c3736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3736t_closed)⟩
noncomputable def c3737M : Machine 4 := unpackMachine4 14943147217
noncomputable def c3737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffc0e33cccfd00c3c300304332
noncomputable def c3737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3737t⟩
theorem c3737t_closed : every (GhostNGram.checkLocal c3737M c3737S 1) c3737t.values = true := by
  decide +kernel
noncomputable def c3737 : VerifiedNonhalting4 := ⟨c3737M,
  GhostNGram.check_neverHalts c3737M c3737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3737t_closed)⟩
noncomputable def c3738M : Machine 4 := unpackMachine4 14943155217
noncomputable def c3738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc0e33ccc3f33f7cfd00c3c300304332
noncomputable def c3738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3738t⟩
theorem c3738t_closed : every (GhostNGram.checkLocal c3738M c3738S 1) c3738t.values = true := by
  decide +kernel
noncomputable def c3738 : VerifiedNonhalting4 := ⟨c3738M,
  GhostNGram.check_neverHalts c3738M c3738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3738t_closed)⟩
noncomputable def c3739M : Machine 4 := unpackMachine4 14943179217
noncomputable def c3739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff43c133f7ff000c3c30f3c00c1
noncomputable def c3739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcff330fffce0ccbc0ef338cf3
noncomputable def c3739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3739tl c3739tr
noncomputable def c3739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3739t⟩
theorem c3739tl_closed : every (GhostNGram.checkLocal c3739M c3739S 1) c3739tl.values = true := by
  decide +kernel
theorem c3739tr_closed : every (GhostNGram.checkLocal c3739M c3739S 1) c3739tr.values = true := by
  decide +kernel
theorem c3739t_closed : every (GhostNGram.checkLocal c3739M c3739S 1) c3739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3739tl c3739tr (by decide +kernel) c3739tl_closed c3739tr_closed
noncomputable def c3739 : VerifiedNonhalting4 := ⟨c3739M,
  GhostNGram.check_neverHalts c3739M c3739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3739t_closed)⟩
noncomputable def c3740M : Machine 4 := unpackMachine4 16223043217
noncomputable def c3740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30ffc33f03803333cc00ef0c833203040303007c0130c8c0e
noncomputable def c3740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3740t⟩
theorem c3740t_closed : every (GhostNGram.checkLocal c3740M c3740S 1) c3740t.values = true := by
  decide +kernel
noncomputable def c3740 : VerifiedNonhalting4 := ⟨c3740M,
  GhostNGram.check_neverHalts c3740M c3740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3740t_closed)⟩
noncomputable def c3741M : Machine 4 := unpackMachine4 21343043237
noncomputable def c3741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffc0e33cc0c100c000c0330332
noncomputable def c3741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3741t⟩
theorem c3741t_closed : every (GhostNGram.checkLocal c3741M c3741S 1) c3741t.values = true := by
  decide +kernel
noncomputable def c3741 : VerifiedNonhalting4 := ⟨c3741M,
  GhostNGram.check_neverHalts c3741M c3741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3741t_closed)⟩
noncomputable def c3742M : Machine 4 := unpackMachine4 21343043277
noncomputable def c3742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8c32f0cbccc00c00cc33300c1
noncomputable def c3742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf330fcc33c03bc0e00cfc33
noncomputable def c3742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c3742tl c3742tr
noncomputable def c3742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3742t⟩
theorem c3742tl_closed : every (GhostNGram.checkLocal c3742M c3742S 1) c3742tl.values = true := by
  decide +kernel
theorem c3742tr_closed : every (GhostNGram.checkLocal c3742M c3742S 1) c3742tr.values = true := by
  decide +kernel
theorem c3742t_closed : every (GhostNGram.checkLocal c3742M c3742S 1) c3742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c3742tl c3742tr (by decide +kernel) c3742tl_closed c3742tr_closed
noncomputable def c3742 : VerifiedNonhalting4 := ⟨c3742M,
  GhostNGram.check_neverHalts c3742M c3742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3742t_closed)⟩
noncomputable def c3743M : Machine 4 := unpackMachine4 21343043297
noncomputable def c3743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcc3f0cfcff3ff38cf300fff0e0ccbc0e030403003c00cc0f07cce
noncomputable def c3743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3743t⟩
theorem c3743t_closed : every (GhostNGram.checkLocal c3743M c3743S 1) c3743t.values = true := by
  decide +kernel
noncomputable def c3743 : VerifiedNonhalting4 := ⟨c3743M,
  GhostNGram.check_neverHalts c3743M c3743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3743t_closed)⟩
noncomputable def c3744M : Machine 4 := unpackMachine4 21343043337
noncomputable def c3744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff03bf0e33cc0c100c03300330332
noncomputable def c3744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3744t⟩
theorem c3744t_closed : every (GhostNGram.checkLocal c3744M c3744S 1) c3744t.values = true := by
  decide +kernel
noncomputable def c3744 : VerifiedNonhalting4 := ⟨c3744M,
  GhostNGram.check_neverHalts c3744M c3744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3744t_closed)⟩
noncomputable def c3745M : Machine 4 := unpackMachine4 21343043377
noncomputable def c3745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3ff038cf303040300330332
noncomputable def c3745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3745t⟩
theorem c3745t_closed : every (GhostNGram.checkLocal c3745M c3745S 1) c3745t.values = true := by
  decide +kernel
noncomputable def c3745 : VerifiedNonhalting4 := ⟨c3745M,
  GhostNGram.check_neverHalts c3745M c3745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3745t_closed)⟩
noncomputable def c3746M : Machine 4 := unpackMachine4 21343043397
noncomputable def c3746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03bf0e0cc8cf23fc8fcc03040cc00c00f033303c1
noncomputable def c3746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc33f3cfff3f3fccc3fff3833333cfc3f
noncomputable def c3746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c3746tl c3746tr
noncomputable def c3746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3746t⟩
theorem c3746tl_closed : every (GhostNGram.checkLocal c3746M c3746S 1) c3746tl.values = true := by
  decide +kernel
theorem c3746tr_closed : every (GhostNGram.checkLocal c3746M c3746S 1) c3746tr.values = true := by
  decide +kernel
theorem c3746t_closed : every (GhostNGram.checkLocal c3746M c3746S 1) c3746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c3746tl c3746tr (by decide +kernel) c3746tl_closed c3746tr_closed
noncomputable def c3746 : VerifiedNonhalting4 := ⟨c3746M,
  GhostNGram.check_neverHalts c3746M c3746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3746t_closed)⟩
noncomputable def c3747M : Machine 4 := unpackMachine4 21343043477
noncomputable def c3747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03833230380c100c00f003f03c1
noncomputable def c3747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc03f30fccf3fc3bcceff38ff3
noncomputable def c3747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3747tl c3747tr
noncomputable def c3747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3747t⟩
theorem c3747tl_closed : every (GhostNGram.checkLocal c3747M c3747S 1) c3747tl.values = true := by
  decide +kernel
theorem c3747tr_closed : every (GhostNGram.checkLocal c3747M c3747S 1) c3747tr.values = true := by
  decide +kernel
theorem c3747t_closed : every (GhostNGram.checkLocal c3747M c3747S 1) c3747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3747tl c3747tr (by decide +kernel) c3747tl_closed c3747tr_closed
noncomputable def c3747 : VerifiedNonhalting4 := ⟨c3747M,
  GhostNGram.check_neverHalts c3747M c3747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3747t_closed)⟩
noncomputable def c3748M : Machine 4 := unpackMachine4 21343043497
noncomputable def c3748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3ff038cf3030403003f0332
noncomputable def c3748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3748t⟩
theorem c3748t_closed : every (GhostNGram.checkLocal c3748M c3748S 1) c3748t.values = true := by
  decide +kernel
noncomputable def c3748 : VerifiedNonhalting4 := ⟨c3748M,
  GhostNGram.check_neverHalts c3748M c3748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3748t_closed)⟩
noncomputable def c3749M : Machine 4 := unpackMachine4 21343043537
noncomputable def c3749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f33cfcceff38ff3f0383c10cc80fc00c03f00307f0e
noncomputable def c3749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3749t⟩
theorem c3749t_closed : every (GhostNGram.checkLocal c3749M c3749S 1) c3749t.values = true := by
  decide +kernel
noncomputable def c3749 : VerifiedNonhalting4 := ⟨c3749M,
  GhostNGram.check_neverHalts c3749M c3749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3749t_closed)⟩
noncomputable def c3750M : Machine 4 := unpackMachine4 21343043557
noncomputable def c3750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfccf3f33bfce3fcc332f0380c100c00fc0f07f0e
noncomputable def c3750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3750t⟩
theorem c3750t_closed : every (GhostNGram.checkLocal c3750M c3750S 1) c3750t.values = true := by
  decide +kernel
noncomputable def c3750 : VerifiedNonhalting4 := ⟨c3750M,
  GhostNGram.check_neverHalts c3750M c3750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3750t_closed)⟩
noncomputable def c3751M : Machine 4 := unpackMachine4 21343043577
noncomputable def c3751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcf3f33fcff3ff38cf330fff0e0fcbc0e030403003f03fc0ccbcce
noncomputable def c3751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3751t⟩
theorem c3751t_closed : every (GhostNGram.checkLocal c3751M c3751S 1) c3751t.values = true := by
  decide +kernel
noncomputable def c3751 : VerifiedNonhalting4 := ⟨c3751M,
  GhostNGram.check_neverHalts c3751M c3751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3751t_closed)⟩
noncomputable def c3752M : Machine 4 := unpackMachine4 21343043597
noncomputable def c3752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce0ccbc0efc380c100c00f003f03c1
noncomputable def c3752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cfc3f33f3bfce33ccff3
noncomputable def c3752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c3752tl c3752tr
noncomputable def c3752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3752t⟩
theorem c3752tl_closed : every (GhostNGram.checkLocal c3752M c3752S 1) c3752tl.values = true := by
  decide +kernel
theorem c3752tr_closed : every (GhostNGram.checkLocal c3752M c3752S 1) c3752tr.values = true := by
  decide +kernel
theorem c3752t_closed : every (GhostNGram.checkLocal c3752M c3752S 1) c3752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c3752tl c3752tr (by decide +kernel) c3752tl_closed c3752tr_closed
noncomputable def c3752 : VerifiedNonhalting4 := ⟨c3752M,
  GhostNGram.check_neverHalts c3752M c3752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3752t_closed)⟩
noncomputable def c3753M : Machine 4 := unpackMachine4 22623091217
noncomputable def c3753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff03bf0e33cc0cd00c03300304332
noncomputable def c3753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3753t⟩
theorem c3753t_closed : every (GhostNGram.checkLocal c3753M c3753S 1) c3753t.values = true := by
  decide +kernel
noncomputable def c3753 : VerifiedNonhalting4 := ⟨c3753M,
  GhostNGram.check_neverHalts c3753M c3753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3753t_closed)⟩
noncomputable def c3754M : Machine 4 := unpackMachine4 22623171217
noncomputable def c3754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f33cfcceff38ff3f0380fd0cc80c100c03f00f07f0e
noncomputable def c3754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3754t⟩
theorem c3754t_closed : every (GhostNGram.checkLocal c3754M c3754S 1) c3754t.values = true := by
  decide +kernel
noncomputable def c3754 : VerifiedNonhalting4 := ⟨c3754M,
  GhostNGram.check_neverHalts c3754M c3754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3754t_closed)⟩
noncomputable def c3755M : Machine 4 := unpackMachine4 869451237
noncomputable def c3755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3fccb3323ccbc3ef3370c1333700c00c3c300304332
noncomputable def c3755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3755t⟩
theorem c3755t_closed : every (GhostNGram.checkLocal c3755M c3755S 1) c3755t.values = true := by
  decide +kernel
noncomputable def c3755 : VerifiedNonhalting4 := ⟨c3755M,
  GhostNGram.check_neverHalts c3755M c3755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3755t_closed)⟩
noncomputable def c3756M : Machine 4 := unpackMachine4 869451257
noncomputable def c3756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8ccdf33403200040c100c3c30c0330c1
noncomputable def c3756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333cff320ccb3323ccbc3e
noncomputable def c3756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3756tl c3756tr
noncomputable def c3756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3756t⟩
theorem c3756tl_closed : every (GhostNGram.checkLocal c3756M c3756S 1) c3756tl.values = true := by
  decide +kernel
theorem c3756tr_closed : every (GhostNGram.checkLocal c3756M c3756S 1) c3756tr.values = true := by
  decide +kernel
theorem c3756t_closed : every (GhostNGram.checkLocal c3756M c3756S 1) c3756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3756tl c3756tr (by decide +kernel) c3756tl_closed c3756tr_closed
noncomputable def c3756 : VerifiedNonhalting4 := ⟨c3756M,
  GhostNGram.check_neverHalts c3756M c3756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3756t_closed)⟩
noncomputable def c3757M : Machine 4 := unpackMachine4 869451277
noncomputable def c3757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccd00c80c100c3c30c0330c1
noncomputable def c3757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc3eccc8f32fcc8c33
noncomputable def c3757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3757tl c3757tr
noncomputable def c3757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3757t⟩
theorem c3757tl_closed : every (GhostNGram.checkLocal c3757M c3757S 1) c3757tl.values = true := by
  decide +kernel
theorem c3757tr_closed : every (GhostNGram.checkLocal c3757M c3757S 1) c3757tr.values = true := by
  decide +kernel
theorem c3757t_closed : every (GhostNGram.checkLocal c3757M c3757S 1) c3757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3757tl c3757tr (by decide +kernel) c3757tl_closed c3757tr_closed
noncomputable def c3757 : VerifiedNonhalting4 := ⟨c3757M,
  GhostNGram.check_neverHalts c3757M c3757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3757t_closed)⟩
noncomputable def c3758M : Machine 4 := unpackMachine4 869451297
noncomputable def c3758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccd30c80c100c3c30c0330c1
noncomputable def c3758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc3eccc8f32fcc8033
noncomputable def c3758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3758tl c3758tr
noncomputable def c3758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3758t⟩
theorem c3758tl_closed : every (GhostNGram.checkLocal c3758M c3758S 1) c3758tl.values = true := by
  decide +kernel
theorem c3758tr_closed : every (GhostNGram.checkLocal c3758M c3758S 1) c3758tr.values = true := by
  decide +kernel
theorem c3758t_closed : every (GhostNGram.checkLocal c3758M c3758S 1) c3758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3758tl c3758tr (by decide +kernel) c3758tl_closed c3758tr_closed
noncomputable def c3758 : VerifiedNonhalting4 := ⟨c3758M,
  GhostNGram.check_neverHalts c3758M c3758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3758t_closed)⟩
noncomputable def c3759M : Machine 4 := unpackMachine4 869451337
noncomputable def c3759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f8cf33337ccd0ccb00c0307c3000c0c3000300cd
noncomputable def c3759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3759t⟩
theorem c3759t_closed : every (GhostNGram.checkLocal c3759M c3759S 1) c3759t.values = true := by
  decide +kernel
noncomputable def c3759 : VerifiedNonhalting4 := ⟨c3759M,
  GhostNGram.check_neverHalts c3759M c3759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3759t_closed)⟩
noncomputable def c3760M : Machine 4 := unpackMachine4 869451357
noncomputable def c3760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334c01f0040c1003300c00c0c30f0c0001
noncomputable def c3760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfc3e30cfc330cc803ef334032f0c8c3e
noncomputable def c3760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3760tl c3760tr
noncomputable def c3760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3760t⟩
theorem c3760tl_closed : every (GhostNGram.checkLocal c3760M c3760S 1) c3760tl.values = true := by
  decide +kernel
theorem c3760tr_closed : every (GhostNGram.checkLocal c3760M c3760S 1) c3760tr.values = true := by
  decide +kernel
theorem c3760t_closed : every (GhostNGram.checkLocal c3760M c3760S 1) c3760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3760tl c3760tr (by decide +kernel) c3760tl_closed c3760tr_closed
noncomputable def c3760 : VerifiedNonhalting4 := ⟨c3760M,
  GhostNGram.check_neverHalts c3760M c3760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3760t_closed)⟩
noncomputable def c3761M : Machine 4 := unpackMachine4 869451377
noncomputable def c3761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf3f0c8332f0f8ccdf33700c00c3c300304c32
noncomputable def c3761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3761t⟩
theorem c3761t_closed : every (GhostNGram.checkLocal c3761M c3761S 1) c3761t.values = true := by
  decide +kernel
noncomputable def c3761 : VerifiedNonhalting4 := ⟨c3761M,
  GhostNGram.check_neverHalts c3761M c3761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3761t_closed)⟩
noncomputable def c3762M : Machine 4 := unpackMachine4 869451397
noncomputable def c3762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf30ccbc3e30ccccdf33700c00c3c300307c32
noncomputable def c3762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3762t⟩
theorem c3762t_closed : every (GhostNGram.checkLocal c3762M c3762S 1) c3762t.values = true := by
  decide +kernel
noncomputable def c3762 : VerifiedNonhalting4 := ⟨c3762M,
  GhostNGram.check_neverHalts c3762M c3762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3762t_closed)⟩
noncomputable def c3763M : Machine 4 := unpackMachine4 869451437
noncomputable def c3763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c1033403c00c0c30f0c303c
noncomputable def c3763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3e33ccf32f334332cccbf32
noncomputable def c3763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3763tl c3763tr
noncomputable def c3763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3763t⟩
theorem c3763tl_closed : every (GhostNGram.checkLocal c3763M c3763S 1) c3763tl.values = true := by
  decide +kernel
theorem c3763tr_closed : every (GhostNGram.checkLocal c3763M c3763S 1) c3763tr.values = true := by
  decide +kernel
theorem c3763t_closed : every (GhostNGram.checkLocal c3763M c3763S 1) c3763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3763tl c3763tr (by decide +kernel) c3763tl_closed c3763tr_closed
noncomputable def c3763 : VerifiedNonhalting4 := ⟨c3763M,
  GhostNGram.check_neverHalts c3763M c3763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3763t_closed)⟩
noncomputable def c3764M : Machine 4 := unpackMachine4 869451457
noncomputable def c3764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340c1c3040cd00f303c00c0c30f0c0c01
noncomputable def c3764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03ef0f8cf33ccbf32f334332ccc803e
noncomputable def c3764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3764tl c3764tr
noncomputable def c3764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3764t⟩
theorem c3764tl_closed : every (GhostNGram.checkLocal c3764M c3764S 1) c3764tl.values = true := by
  decide +kernel
theorem c3764tr_closed : every (GhostNGram.checkLocal c3764M c3764S 1) c3764tr.values = true := by
  decide +kernel
theorem c3764t_closed : every (GhostNGram.checkLocal c3764M c3764S 1) c3764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3764tl c3764tr (by decide +kernel) c3764tl_closed c3764tr_closed
noncomputable def c3764 : VerifiedNonhalting4 := ⟨c3764M,
  GhostNGram.check_neverHalts c3764M c3764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3764t_closed)⟩
noncomputable def c3765M : Machine 4 := unpackMachine4 869451477
noncomputable def c3765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ccdf3340c100c3c30c0f30c1
noncomputable def c3765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cff320ccb3323ccbc3e
noncomputable def c3765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3765tl c3765tr
noncomputable def c3765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3765t⟩
theorem c3765tl_closed : every (GhostNGram.checkLocal c3765M c3765S 1) c3765tl.values = true := by
  decide +kernel
theorem c3765tr_closed : every (GhostNGram.checkLocal c3765M c3765S 1) c3765tr.values = true := by
  decide +kernel
theorem c3765t_closed : every (GhostNGram.checkLocal c3765M c3765S 1) c3765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3765tl c3765tr (by decide +kernel) c3765tl_closed c3765tr_closed
noncomputable def c3765 : VerifiedNonhalting4 := ⟨c3765M,
  GhostNGram.check_neverHalts c3765M c3765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3765t_closed)⟩
noncomputable def c3766M : Machine 4 := unpackMachine4 869451497
noncomputable def c3766tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccdf3340c100c3c30c0f30c1
noncomputable def c3766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc3eccc8f32fcc8c33
noncomputable def c3766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3766tl c3766tr
noncomputable def c3766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3766t⟩
theorem c3766tl_closed : every (GhostNGram.checkLocal c3766M c3766S 1) c3766tl.values = true := by
  decide +kernel
theorem c3766tr_closed : every (GhostNGram.checkLocal c3766M c3766S 1) c3766tr.values = true := by
  decide +kernel
theorem c3766t_closed : every (GhostNGram.checkLocal c3766M c3766S 1) c3766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3766tl c3766tr (by decide +kernel) c3766tl_closed c3766tr_closed
noncomputable def c3766 : VerifiedNonhalting4 := ⟨c3766M,
  GhostNGram.check_neverHalts c3766M c3766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3766t_closed)⟩
noncomputable def c3767M : Machine 4 := unpackMachine4 869451537
noncomputable def c3767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fcf3f03fcc3f3c3c03f0cfcffc03f03fc0cf000c3c30f3c303c
noncomputable def c3767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3f3f8332f0fbffe3f37ccd0f343c1fff00c13337fcd
noncomputable def c3767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3767tl c3767tr
noncomputable def c3767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3767t⟩
theorem c3767tl_closed : every (GhostNGram.checkLocal c3767M c3767S 1) c3767tl.values = true := by
  decide +kernel
theorem c3767tr_closed : every (GhostNGram.checkLocal c3767M c3767S 1) c3767tr.values = true := by
  decide +kernel
theorem c3767t_closed : every (GhostNGram.checkLocal c3767M c3767S 1) c3767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3767tl c3767tr (by decide +kernel) c3767tl_closed c3767tr_closed
noncomputable def c3767 : VerifiedNonhalting4 := ⟨c3767M,
  GhostNGram.check_neverHalts c3767M c3767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3767t_closed)⟩
noncomputable def c3768M : Machine 4 := unpackMachine4 869451557
noncomputable def c3768tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff0c0f3cf000c3c3033c0ff0
noncomputable def c3768tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3040c133073fcc3f3cfc0ff3ffc
noncomputable def c3768tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c3768tll c3768tlr
noncomputable def c3768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcfffe33cff3e0cf8f3ef3f83323f37fcdf334fc1ff04ccd0f37c3e
noncomputable def c3768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c3768tl c3768tr
noncomputable def c3768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3768t⟩
theorem c3768tll_closed : every (GhostNGram.checkLocal c3768M c3768S 1) c3768tll.values = true := by
  decide +kernel
theorem c3768tlr_closed : every (GhostNGram.checkLocal c3768M c3768S 1) c3768tlr.values = true := by
  decide +kernel
theorem c3768tl_closed : every (GhostNGram.checkLocal c3768M c3768S 1) c3768tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c3768tll c3768tlr (by decide +kernel) c3768tll_closed c3768tlr_closed
theorem c3768tr_closed : every (GhostNGram.checkLocal c3768M c3768S 1) c3768tr.values = true := by
  decide +kernel
theorem c3768t_closed : every (GhostNGram.checkLocal c3768M c3768S 1) c3768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c3768tl c3768tr (by decide +kernel) c3768tl_closed c3768tr_closed
noncomputable def c3768 : VerifiedNonhalting4 := ⟨c3768M,
  GhostNGram.check_neverHalts c3768M c3768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3768t_closed)⟩
noncomputable def c3769M : Machine 4 := unpackMachine4 869451597
noncomputable def c3769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc332f0f8cf30304ccd00c3c30c0f3ccd
noncomputable def c3769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3769t⟩
theorem c3769t_closed : every (GhostNGram.checkLocal c3769M c3769S 1) c3769t.values = true := by
  decide +kernel
noncomputable def c3769 : VerifiedNonhalting4 := ⟨c3769M,
  GhostNGram.check_neverHalts c3769M c3769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3769t_closed)⟩
noncomputable def c3770M : Machine 4 := unpackMachine4 869459217
noncomputable def c3770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8ccdf33403203070c100c3c30000700d
noncomputable def c3770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333cff320ccb3323ccbc3e
noncomputable def c3770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3770tl c3770tr
noncomputable def c3770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3770t⟩
theorem c3770tl_closed : every (GhostNGram.checkLocal c3770M c3770S 1) c3770tl.values = true := by
  decide +kernel
theorem c3770tr_closed : every (GhostNGram.checkLocal c3770M c3770S 1) c3770tr.values = true := by
  decide +kernel
theorem c3770t_closed : every (GhostNGram.checkLocal c3770M c3770S 1) c3770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3770tl c3770tr (by decide +kernel) c3770tl_closed c3770tr_closed
noncomputable def c3770 : VerifiedNonhalting4 := ⟨c3770M,
  GhostNGram.check_neverHalts c3770M c3770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3770t_closed)⟩
noncomputable def c3771M : Machine 4 := unpackMachine4 869467217
noncomputable def c3771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd33340c100c0c30f0c30c1
noncomputable def c3771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3e33cc03eccc8f32fccb03e
noncomputable def c3771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3771tl c3771tr
noncomputable def c3771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3771t⟩
theorem c3771tl_closed : every (GhostNGram.checkLocal c3771M c3771S 1) c3771tl.values = true := by
  decide +kernel
theorem c3771tr_closed : every (GhostNGram.checkLocal c3771M c3771S 1) c3771tr.values = true := by
  decide +kernel
theorem c3771t_closed : every (GhostNGram.checkLocal c3771M c3771S 1) c3771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3771tl c3771tr (by decide +kernel) c3771tl_closed c3771tr_closed
noncomputable def c3771 : VerifiedNonhalting4 := ⟨c3771M,
  GhostNGram.check_neverHalts c3771M c3771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3771t_closed)⟩
noncomputable def c3772M : Machine 4 := unpackMachine4 2149475217
noncomputable def c3772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cf00ff0f8f32fcc8cf30cc8ccdf3340c100c3c30c307332
noncomputable def c3772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3772t⟩
theorem c3772t_closed : every (GhostNGram.checkLocal c3772M c3772S 1) c3772t.values = true := by
  decide +kernel
noncomputable def c3772 : VerifiedNonhalting4 := ⟨c3772M,
  GhostNGram.check_neverHalts c3772M c3772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3772t_closed)⟩
noncomputable def c3773M : Machine 4 := unpackMachine4 3429475217
noncomputable def c3773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbccd00cb03203070c100c3c300004ccd
noncomputable def c3773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff0cccf3f3cfc3eccc8f32fcc8c33
noncomputable def c3773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3773tl c3773tr
noncomputable def c3773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3773t⟩
theorem c3773tl_closed : every (GhostNGram.checkLocal c3773M c3773S 1) c3773tl.values = true := by
  decide +kernel
theorem c3773tr_closed : every (GhostNGram.checkLocal c3773M c3773S 1) c3773tr.values = true := by
  decide +kernel
theorem c3773t_closed : every (GhostNGram.checkLocal c3773M c3773S 1) c3773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3773tl c3773tr (by decide +kernel) c3773tl_closed c3773tr_closed
noncomputable def c3773 : VerifiedNonhalting4 := ⟨c3773M,
  GhostNGram.check_neverHalts c3773M c3773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3773t_closed)⟩
noncomputable def c3774M : Machine 4 := unpackMachine4 4709475217
noncomputable def c3774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332f334032f0cb0c100c3c300304ccd
noncomputable def c3774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccf3f3ccc333ccbf32f0fbc33
noncomputable def c3774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3774tl c3774tr
noncomputable def c3774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3774t⟩
theorem c3774tl_closed : every (GhostNGram.checkLocal c3774M c3774S 1) c3774tl.values = true := by
  decide +kernel
theorem c3774tr_closed : every (GhostNGram.checkLocal c3774M c3774S 1) c3774tr.values = true := by
  decide +kernel
theorem c3774t_closed : every (GhostNGram.checkLocal c3774M c3774S 1) c3774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3774tl c3774tr (by decide +kernel) c3774tl_closed c3774tr_closed
noncomputable def c3774 : VerifiedNonhalting4 := ⟨c3774M,
  GhostNGram.check_neverHalts c3774M c3774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3774t_closed)⟩
noncomputable def c3775M : Machine 4 := unpackMachine4 5989475217
noncomputable def c3775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332f334c32f0cb0c100c3c300304ccd
noncomputable def c3775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccf3f3cc0333ccbf32f0fbc33
noncomputable def c3775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3775tl c3775tr
noncomputable def c3775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3775t⟩
theorem c3775tl_closed : every (GhostNGram.checkLocal c3775M c3775S 1) c3775tl.values = true := by
  decide +kernel
theorem c3775tr_closed : every (GhostNGram.checkLocal c3775M c3775S 1) c3775tr.values = true := by
  decide +kernel
theorem c3775t_closed : every (GhostNGram.checkLocal c3775M c3775S 1) c3775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3775tl c3775tr (by decide +kernel) c3775tl_closed c3775tr_closed
noncomputable def c3775 : VerifiedNonhalting4 := ⟨c3775M,
  GhostNGram.check_neverHalts c3775M c3775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3775t_closed)⟩
noncomputable def c3776M : Machine 4 := unpackMachine4 8549475217
noncomputable def c3776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f0ccbc3e33cc0cd3337c3000c0c300307ccd
noncomputable def c3776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3776t⟩
theorem c3776t_closed : every (GhostNGram.checkLocal c3776M c3776S 1) c3776t.values = true := by
  decide +kernel
noncomputable def c3776 : VerifiedNonhalting4 := ⟨c3776M,
  GhostNGram.check_neverHalts c3776M c3776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3776t_closed)⟩
noncomputable def c3777M : Machine 4 := unpackMachine4 9829475217
noncomputable def c3777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340c10334ccd0004c0100c0c30f0c3c01
noncomputable def c3777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fc3333cc00f30fbc3ef0c833200f8c33
noncomputable def c3777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3777tl c3777tr
noncomputable def c3777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3777t⟩
theorem c3777tl_closed : every (GhostNGram.checkLocal c3777M c3777S 1) c3777tl.values = true := by
  decide +kernel
theorem c3777tr_closed : every (GhostNGram.checkLocal c3777M c3777S 1) c3777tr.values = true := by
  decide +kernel
theorem c3777t_closed : every (GhostNGram.checkLocal c3777M c3777S 1) c3777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3777tl c3777tr (by decide +kernel) c3777tl_closed c3777tr_closed
noncomputable def c3777 : VerifiedNonhalting4 := ⟨c3777M,
  GhostNGram.check_neverHalts c3777M c3777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3777t_closed)⟩
noncomputable def c3778M : Machine 4 := unpackMachine4 11109475217
noncomputable def c3778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cf00f0ccbc3ef0cfccd30c80c100c3c303337c32
noncomputable def c3778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3778t⟩
theorem c3778t_closed : every (GhostNGram.checkLocal c3778M c3778S 1) c3778t.values = true := by
  decide +kernel
noncomputable def c3778 : VerifiedNonhalting4 := ⟨c3778M,
  GhostNGram.check_neverHalts c3778M c3778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3778t_closed)⟩
noncomputable def c3779M : Machine 4 := unpackMachine4 12389475217
noncomputable def c3779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cf00ff0f8c33f0cfccdf0c80c100c3c303334332
noncomputable def c3779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3779t⟩
theorem c3779t_closed : every (GhostNGram.checkLocal c3779M c3779S 1) c3779t.values = true := by
  decide +kernel
noncomputable def c3779 : VerifiedNonhalting4 := ⟨c3779M,
  GhostNGram.check_neverHalts c3779M c3779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3779t_closed)⟩
noncomputable def c3780M : Machine 4 := unpackMachine4 14949475217
noncomputable def c3780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd33340c100c0c30f0c30c1
noncomputable def c3780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcf300ffc3eccc8f32fcc8cf3
noncomputable def c3780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3780tl c3780tr
noncomputable def c3780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3780t⟩
theorem c3780tl_closed : every (GhostNGram.checkLocal c3780M c3780S 1) c3780tl.values = true := by
  decide +kernel
theorem c3780tr_closed : every (GhostNGram.checkLocal c3780M c3780S 1) c3780tr.values = true := by
  decide +kernel
theorem c3780t_closed : every (GhostNGram.checkLocal c3780M c3780S 1) c3780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3780tl c3780tr (by decide +kernel) c3780tl_closed c3780tr_closed
noncomputable def c3780 : VerifiedNonhalting4 := ⟨c3780M,
  GhostNGram.check_neverHalts c3780M c3780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3780t_closed)⟩
noncomputable def c3781M : Machine 4 := unpackMachine4 16229475217
noncomputable def c3781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccd30040c100c0c30f0c30c1
noncomputable def c3781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccf3f3cc03f00fb03eccc8f32fccbc3e
noncomputable def c3781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3781tl c3781tr
noncomputable def c3781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3781t⟩
theorem c3781tl_closed : every (GhostNGram.checkLocal c3781M c3781S 1) c3781tl.values = true := by
  decide +kernel
theorem c3781tr_closed : every (GhostNGram.checkLocal c3781M c3781S 1) c3781tr.values = true := by
  decide +kernel
theorem c3781t_closed : every (GhostNGram.checkLocal c3781M c3781S 1) c3781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3781tl c3781tr (by decide +kernel) c3781tl_closed c3781tr_closed
noncomputable def c3781 : VerifiedNonhalting4 := ⟨c3781M,
  GhostNGram.check_neverHalts c3781M c3781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3781t_closed)⟩
noncomputable def c3782M : Machine 4 := unpackMachine4 17509475217
noncomputable def c3782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbccd30cb0c100c3c300304ccd
noncomputable def c3782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccf3f3cfc3eccc8f32fccbc33
noncomputable def c3782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3782tl c3782tr
noncomputable def c3782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3782t⟩
theorem c3782tl_closed : every (GhostNGram.checkLocal c3782M c3782S 1) c3782tl.values = true := by
  decide +kernel
theorem c3782tr_closed : every (GhostNGram.checkLocal c3782M c3782S 1) c3782tr.values = true := by
  decide +kernel
theorem c3782t_closed : every (GhostNGram.checkLocal c3782M c3782S 1) c3782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3782tl c3782tr (by decide +kernel) c3782tl_closed c3782tr_closed
noncomputable def c3782 : VerifiedNonhalting4 := ⟨c3782M,
  GhostNGram.check_neverHalts c3782M c3782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3782t_closed)⟩
noncomputable def c3783M : Machine 4 := unpackMachine4 18789475217
noncomputable def c3783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccbccdf0cb0c100c3c300304ccd
noncomputable def c3783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccf3f3ccc333ccbf32f0fbc33
noncomputable def c3783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3783tl c3783tr
noncomputable def c3783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3783t⟩
theorem c3783tl_closed : every (GhostNGram.checkLocal c3783M c3783S 1) c3783tl.values = true := by
  decide +kernel
theorem c3783tr_closed : every (GhostNGram.checkLocal c3783M c3783S 1) c3783tr.values = true := by
  decide +kernel
theorem c3783t_closed : every (GhostNGram.checkLocal c3783M c3783S 1) c3783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3783tl c3783tr (by decide +kernel) c3783tl_closed c3783tr_closed
noncomputable def c3783 : VerifiedNonhalting4 := ⟨c3783M,
  GhostNGram.check_neverHalts c3783M c3783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3783t_closed)⟩
noncomputable def c3784M : Machine 4 := unpackMachine4 25189475217
noncomputable def c3784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffc3e33cfcf33337ccd00c3c300304332
noncomputable def c3784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3784t⟩
theorem c3784t_closed : every (GhostNGram.checkLocal c3784M c3784S 1) c3784t.values = true := by
  decide +kernel
noncomputable def c3784 : VerifiedNonhalting4 := ⟨c3784M,
  GhostNGram.check_neverHalts c3784M c3784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3784t_closed)⟩
noncomputable def c3785M : Machine 4 := unpackMachine4 869491237
noncomputable def c3785tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc0ff0f3c30f033c03f0fcc33303cc3c3000c30300cc00f0
noncomputable def c3785tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff300c10f330ccf3333ccfc3330c3c33c0c003300c0c300cc
noncomputable def c3785tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c3785tll c3785tlr
noncomputable def c3785trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f37fcd0f34ccdf3373cd0334fc1ff043c13307cc1cf070cd
noncomputable def c3785trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cfcfefffbcf33cf833eccfbf32ccc8f32f0fbf3e
noncomputable def c3785tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3785trl c3785trr
noncomputable def c3785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c3785tl c3785tr
noncomputable def c3785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3785t⟩
theorem c3785tll_closed : every (GhostNGram.checkLocal c3785M c3785S 1) c3785tll.values = true := by
  decide +kernel
theorem c3785tlr_closed : every (GhostNGram.checkLocal c3785M c3785S 1) c3785tlr.values = true := by
  decide +kernel
theorem c3785tl_closed : every (GhostNGram.checkLocal c3785M c3785S 1) c3785tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c3785tll c3785tlr (by decide +kernel) c3785tll_closed c3785tlr_closed
theorem c3785trl_closed : every (GhostNGram.checkLocal c3785M c3785S 1) c3785trl.values = true := by
  decide +kernel
theorem c3785trr_closed : every (GhostNGram.checkLocal c3785M c3785S 1) c3785trr.values = true := by
  decide +kernel
theorem c3785tr_closed : every (GhostNGram.checkLocal c3785M c3785S 1) c3785tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3785trl c3785trr (by decide +kernel) c3785trl_closed c3785trr_closed
theorem c3785t_closed : every (GhostNGram.checkLocal c3785M c3785S 1) c3785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c3785tl c3785tr (by decide +kernel) c3785tl_closed c3785tr_closed
noncomputable def c3785 : VerifiedNonhalting4 := ⟨c3785M,
  GhostNGram.check_neverHalts c3785M c3785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3785t_closed)⟩
noncomputable def c3786M : Machine 4 := unpackMachine4 869491257
noncomputable def c3786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0f8cf33ccbccd0ccbf32c307f0c030430c00c3c303c30ccd
noncomputable def c3786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3786t⟩
theorem c3786t_closed : every (GhostNGram.checkLocal c3786M c3786S 1) c3786t.values = true := by
  decide +kernel
noncomputable def c3786 : VerifiedNonhalting4 := ⟨c3786M,
  GhostNGram.check_neverHalts c3786M c3786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3786t_closed)⟩
noncomputable def c3787M : Machine 4 := unpackMachine4 869491297
noncomputable def c3787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340c1c304ccdcc30f0c00c3c300c33f0c
noncomputable def c3787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333ccc3eccc8f32fccbc3e
noncomputable def c3787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3787tl c3787tr
noncomputable def c3787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3787t⟩
theorem c3787tl_closed : every (GhostNGram.checkLocal c3787M c3787S 1) c3787tl.values = true := by
  decide +kernel
theorem c3787tr_closed : every (GhostNGram.checkLocal c3787M c3787S 1) c3787tr.values = true := by
  decide +kernel
theorem c3787t_closed : every (GhostNGram.checkLocal c3787M c3787S 1) c3787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3787tl c3787tr (by decide +kernel) c3787tl_closed c3787tr_closed
noncomputable def c3787 : VerifiedNonhalting4 := ⟨c3787M,
  GhostNGram.check_neverHalts c3787M c3787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3787t_closed)⟩
noncomputable def c3788M : Machine 4 := unpackMachine4 869491337
noncomputable def c3788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33cccf03030c3c33ff00033f3000c3c30f3c0c0c
noncomputable def c3788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3fcfbcfefffbfcd0ccbccd0304ccd3f37c3e
noncomputable def c3788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3788tl c3788tr
noncomputable def c3788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3788t⟩
theorem c3788tl_closed : every (GhostNGram.checkLocal c3788M c3788S 1) c3788tl.values = true := by
  decide +kernel
theorem c3788tr_closed : every (GhostNGram.checkLocal c3788M c3788S 1) c3788tr.values = true := by
  decide +kernel
theorem c3788t_closed : every (GhostNGram.checkLocal c3788M c3788S 1) c3788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3788tl c3788tr (by decide +kernel) c3788tl_closed c3788tr_closed
noncomputable def c3788 : VerifiedNonhalting4 := ⟨c3788M,
  GhostNGram.check_neverHalts c3788M c3788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3788t_closed)⟩
noncomputable def c3789M : Machine 4 := unpackMachine4 869491357
noncomputable def c3789tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3000c1fcfc3fff00cc33ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c3789tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f30f3ccfc3e3ccf8ff3e3ff3403323c334fccd3cf34f03e
noncomputable def c3789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c3789tl c3789tr
noncomputable def c3789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3789t⟩
theorem c3789tl_closed : every (GhostNGram.checkLocal c3789M c3789S 2) c3789tl.values = true := by
  decide +kernel
theorem c3789tr_closed : every (GhostNGram.checkLocal c3789M c3789S 2) c3789tr.values = true := by
  decide +kernel
theorem c3789t_closed : every (GhostNGram.checkLocal c3789M c3789S 2) c3789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c3789tl c3789tr (by decide +kernel) c3789tl_closed c3789tr_closed
noncomputable def c3789 : VerifiedNonhalting4 := ⟨c3789M,
  GhostNGram.check_neverHalts c3789M c3789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3789t_closed)⟩
noncomputable def c3790M : Machine 4 := unpackMachine4 869491377
noncomputable def c3790tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3000c1fcfc3fff00cc303f30fc3c00330000c3f0300ccc3fcf0
noncomputable def c3790tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f30f3cc0c3e3ccf8ff3e3ff3403323c3340ccd3cf34f03e
noncomputable def c3790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c3790tl c3790tr
noncomputable def c3790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c3790t⟩
theorem c3790tl_closed : every (GhostNGram.checkLocal c3790M c3790S 2) c3790tl.values = true := by
  decide +kernel
theorem c3790tr_closed : every (GhostNGram.checkLocal c3790M c3790S 2) c3790tr.values = true := by
  decide +kernel
theorem c3790t_closed : every (GhostNGram.checkLocal c3790M c3790S 2) c3790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c3790tl c3790tr (by decide +kernel) c3790tl_closed c3790tr_closed
noncomputable def c3790 : VerifiedNonhalting4 := ⟨c3790M,
  GhostNGram.check_neverHalts c3790M c3790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3790t_closed)⟩
noncomputable def c3791M : Machine 4 := unpackMachine4 869491437
noncomputable def c3791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3cf3f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c3791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcfcfef0fbf3efff8fcdff37ccd0304ccd0f34332
noncomputable def c3791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3791tl c3791tr
noncomputable def c3791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3791t⟩
theorem c3791tl_closed : every (GhostNGram.checkLocal c3791M c3791S 1) c3791tl.values = true := by
  decide +kernel
theorem c3791tr_closed : every (GhostNGram.checkLocal c3791M c3791S 1) c3791tr.values = true := by
  decide +kernel
theorem c3791t_closed : every (GhostNGram.checkLocal c3791M c3791S 1) c3791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3791tl c3791tr (by decide +kernel) c3791tl_closed c3791tr_closed
noncomputable def c3791 : VerifiedNonhalting4 := ⟨c3791M,
  GhostNGram.check_neverHalts c3791M c3791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3791t_closed)⟩
noncomputable def c3792M : Machine 4 := unpackMachine4 869491457
noncomputable def c3792tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c3792tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1f007f010307cfc0cf0f3cfcf3ffc
noncomputable def c3792tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c3792tll c3792tlr
noncomputable def c3792trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcdf3343cd3f37f0d3f07fc1f034ccd
noncomputable def c3792trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3f3fbffe33ccf3e30fbc3e0cfbf3e
noncomputable def c3792tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3792trl c3792trr
noncomputable def c3792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c3792tl c3792tr
noncomputable def c3792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3792t⟩
theorem c3792tll_closed : every (GhostNGram.checkLocal c3792M c3792S 1) c3792tll.values = true := by
  decide +kernel
theorem c3792tlr_closed : every (GhostNGram.checkLocal c3792M c3792S 1) c3792tlr.values = true := by
  decide +kernel
theorem c3792tl_closed : every (GhostNGram.checkLocal c3792M c3792S 1) c3792tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c3792tll c3792tlr (by decide +kernel) c3792tll_closed c3792tlr_closed
theorem c3792trl_closed : every (GhostNGram.checkLocal c3792M c3792S 1) c3792trl.values = true := by
  decide +kernel
theorem c3792trr_closed : every (GhostNGram.checkLocal c3792M c3792S 1) c3792trr.values = true := by
  decide +kernel
theorem c3792tr_closed : every (GhostNGram.checkLocal c3792M c3792S 1) c3792tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3792trl c3792trr (by decide +kernel) c3792trl_closed c3792trr_closed
theorem c3792t_closed : every (GhostNGram.checkLocal c3792M c3792S 1) c3792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c3792tl c3792tr (by decide +kernel) c3792tl_closed c3792tr_closed
noncomputable def c3792 : VerifiedNonhalting4 := ⟨c3792M,
  GhostNGram.check_neverHalts c3792M c3792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3792t_closed)⟩
noncomputable def c3793M : Machine 4 := unpackMachine4 869491497
noncomputable def c3793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f334332f0fbf3c030433c00c3c303cf0ccd
noncomputable def c3793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3793t⟩
theorem c3793t_closed : every (GhostNGram.checkLocal c3793M c3793S 1) c3793t.values = true := by
  decide +kernel
noncomputable def c3793 : VerifiedNonhalting4 := ⟨c3793M,
  GhostNGram.check_neverHalts c3793M c3793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3793t_closed)⟩
noncomputable def c3794M : Machine 4 := unpackMachine4 869491537
noncomputable def c3794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc33f3cfcfcf033c3cf00fcffc3cf00fc3f3000c3c3003c3c3c
noncomputable def c3794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3f3fbc3efcfbffeff37ccd3f343c1fff00c13334332
noncomputable def c3794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3794tl c3794tr
noncomputable def c3794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3794t⟩
theorem c3794tl_closed : every (GhostNGram.checkLocal c3794M c3794S 1) c3794tl.values = true := by
  decide +kernel
theorem c3794tr_closed : every (GhostNGram.checkLocal c3794M c3794S 1) c3794tr.values = true := by
  decide +kernel
theorem c3794t_closed : every (GhostNGram.checkLocal c3794M c3794S 1) c3794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3794tl c3794tr (by decide +kernel) c3794tl_closed c3794tr_closed
noncomputable def c3794 : VerifiedNonhalting4 := ⟨c3794M,
  GhostNGram.check_neverHalts c3794M c3794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3794t_closed)⟩
noncomputable def c3795M : Machine 4 := unpackMachine4 869491557
noncomputable def c3795tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3ffc0cf0f3cfcf3cf0ffc033000c3c30fcc3c3c
noncomputable def c3795tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3fcfbcfefffbfcd0ccbccd0334ccd3f37c3e
noncomputable def c3795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3795tl c3795tr
noncomputable def c3795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3795t⟩
theorem c3795tl_closed : every (GhostNGram.checkLocal c3795M c3795S 1) c3795tl.values = true := by
  decide +kernel
theorem c3795tr_closed : every (GhostNGram.checkLocal c3795M c3795S 1) c3795tr.values = true := by
  decide +kernel
theorem c3795t_closed : every (GhostNGram.checkLocal c3795M c3795S 1) c3795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3795tl c3795tr (by decide +kernel) c3795tl_closed c3795tr_closed
noncomputable def c3795 : VerifiedNonhalting4 := ⟨c3795M,
  GhostNGram.check_neverHalts c3795M c3795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3795t_closed)⟩
noncomputable def c3796M : Machine 4 := unpackMachine4 869491577
noncomputable def c3796t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f300cc8f03e033f800c1000c3f0300ccf0f0cd
noncomputable def c3796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c3796t⟩
theorem c3796t_closed : every (GhostNGram.checkLocal c3796M c3796S 2) c3796t.values = true := by
  decide +kernel
noncomputable def c3796 : VerifiedNonhalting4 := ⟨c3796M,
  GhostNGram.check_neverHalts c3796M c3796S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3796t_closed)⟩
noncomputable def c3797M : Machine 4 := unpackMachine4 3429499217
noncomputable def c3797tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8ede0000e080000064382000e01db0f5274800038279d20000e080005b1420100003b62876716000020100000000600ef580001800000000c8040778003b2d
noncomputable def c3797tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3db147933be201da78e338800060f9c760001e4c00380037937c66000e368e93800048301de000163a3388004db201de3b6234b6f38000483
noncomputable def c3797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 103302018) c3797tl c3797tr
noncomputable def c3797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xed800ed6c500018000), (unpackWindows 12 3 5 0x9c76f8ce3389df18ede03bde74a4e9dbce749c0038000), c3797t⟩
theorem c3797tl_closed : every (GhostNGram.checkLocal c3797M c3797S 2) c3797tl.values = true := by
  decide +kernel
theorem c3797tr_closed : every (GhostNGram.checkLocal c3797M c3797S 2) c3797tr.values = true := by
  decide +kernel
theorem c3797t_closed : every (GhostNGram.checkLocal c3797M c3797S 2) c3797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 103302018) c3797tl c3797tr (by decide +kernel) c3797tl_closed c3797tr_closed
noncomputable def c3797 : VerifiedNonhalting4 := ⟨c3797M,
  GhostNGram.check_neverHalts c3797M c3797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3797t_closed)⟩
noncomputable def c3798M : Machine 4 := unpackMachine4 4709499217
noncomputable def c3798tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9c580000e080038076c3d49d20000e09874800038200016c508040000ed8a1d00000000600ef580001800000000c8040778003b2d
noncomputable def c3798tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3be201da78e338800060f000e000de4c003db147937c66000e368e93800048300018a10e08077800058e01de3b6234a2c38000483
noncomputable def c3798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c3798tl c3798tr
noncomputable def c3798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xed800ed6c500018000), (unpackWindows 11 3 5 0xf8ce3389df101df38b1874a4e98b0e749c0038000), c3798t⟩
theorem c3798tl_closed : every (GhostNGram.checkLocal c3798M c3798S 2) c3798tl.values = true := by
  decide +kernel
theorem c3798tr_closed : every (GhostNGram.checkLocal c3798M c3798S 2) c3798tr.values = true := by
  decide +kernel
theorem c3798t_closed : every (GhostNGram.checkLocal c3798M c3798S 2) c3798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c3798tl c3798tr (by decide +kernel) c3798tl_closed c3798tr_closed
noncomputable def c3798 : VerifiedNonhalting4 := ⟨c3798M,
  GhostNGram.check_neverHalts c3798M c3798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3798t_closed)⟩
noncomputable def c3799M : Machine 4 := unpackMachine4 5989499217
noncomputable def c3799tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x190e080038076c3d49d20000e0a2c4800038200016c508040000ed8a1d00000000600ef580001800000000c8040778003b2d
noncomputable def c3799tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3be201da78e338800060f000e000de4c003db147933a4e000120d893800048301de00016380778ed88d27c66000e36a7160000483
noncomputable def c3799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 103302018) c3799tl c3799tr
noncomputable def c3799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xed800ed6c500018000), (unpackWindows 11 3 5 0xf8ce3389df101df38b22c4a4e9624e749c0038000), c3799t⟩
theorem c3799tl_closed : every (GhostNGram.checkLocal c3799M c3799S 2) c3799tl.values = true := by
  decide +kernel
theorem c3799tr_closed : every (GhostNGram.checkLocal c3799M c3799S 2) c3799tr.values = true := by
  decide +kernel
theorem c3799t_closed : every (GhostNGram.checkLocal c3799M c3799S 2) c3799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 103302018) c3799tl c3799tr (by decide +kernel) c3799tl_closed c3799tr_closed
noncomputable def c3799 : VerifiedNonhalting4 := ⟨c3799M,
  GhostNGram.check_neverHalts c3799M c3799S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3799t_closed)⟩
noncomputable def c3800M : Machine 4 := unpackMachine4 9829499217
noncomputable def c3800tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1deca62915f19b298a457c660032914003d314c3d000e01db0f6719800ca4500003b628740005b1420100018a62874000000320100000000600ef5800018000014c508040778003b2d
noncomputable def c3800tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x628438201de000163a71d800038249d20000e0b674800038200000190e0a3388194c4d3be34c53136719e298a4501df8a62915f19e298a453be20653136338d314c4d
noncomputable def c3800tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2686957750853) c3800tll c3800tlr
noncomputable def c3800trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x271980038da3a4e000120e7198ed88d201de3b62349f198ed88d27c66000e368077e2988d27c678a62349f19b2988d29c660032348077b2988d29c66ca6234a719e2988d2
noncomputable def c3800trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xef880769e38ce201da78cef8db149e33be34c5278e338d3149e38ce36c5278e3388000db33be2065278c003d3147938ce2000183c0038003793000f6c51e4e33881949e3
noncomputable def c3800tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2453365851267) c3800trl c3800trr
noncomputable def c3800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2137148934354) c3800tl c3800tr
noncomputable def c3800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x76c6298653001dad8a5314032800300018000), (unpackWindows 12 3 5 0x9c7738cdf19c6713be203bf674a4e98ece749c0038000), c3800t⟩
theorem c3800tll_closed : every (GhostNGram.checkLocal c3800M c3800S 2) c3800tll.values = true := by
  decide +kernel
theorem c3800tlr_closed : every (GhostNGram.checkLocal c3800M c3800S 2) c3800tlr.values = true := by
  decide +kernel
theorem c3800tl_closed : every (GhostNGram.checkLocal c3800M c3800S 2) c3800tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2686957750853) c3800tll c3800tlr (by decide +kernel) c3800tll_closed c3800tlr_closed
theorem c3800trl_closed : every (GhostNGram.checkLocal c3800M c3800S 2) c3800trl.values = true := by
  decide +kernel
theorem c3800trr_closed : every (GhostNGram.checkLocal c3800M c3800S 2) c3800trr.values = true := by
  decide +kernel
theorem c3800tr_closed : every (GhostNGram.checkLocal c3800M c3800S 2) c3800tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2453365851267) c3800trl c3800trr (by decide +kernel) c3800trl_closed c3800trr_closed
theorem c3800t_closed : every (GhostNGram.checkLocal c3800M c3800S 2) c3800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2137148934354) c3800tl c3800tr (by decide +kernel) c3800tl_closed c3800tr_closed
noncomputable def c3800 : VerifiedNonhalting4 := ⟨c3800M,
  GhostNGram.check_neverHalts c3800M c3800S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3800t_closed)⟩
noncomputable def c3801M : Machine 4 := unpackMachine4 11109499217
noncomputable def c3801tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1db89624f5af8e25893d000f6c4b0d40768003b25000f2c4b0d40038076c35000189624740004b1220100016c48805f1a8000da800000000600ed480001800000000c8040000ed891d
noncomputable def c3801tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6438200018910e09af8801bb553b5e0ddb115f178376c458be2006ed55f17cb12c453b5f6c4b1162f8eed893d01dbbb624f5af8eed893d3b5f2c4b115f17db12c45
noncomputable def c3801tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2403271543101) c3801tll c3801tlr
noncomputable def c3801trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8be2000df69af8801b7da8be3bb61f28076eed87ca6be3bb61f29af880037da6be23b61f2a2f8e2587ca01da3b61f28076e2587ca6be2002aafa2f8800aabe6be38961f2a2f88ed87ca
noncomputable def c3801trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1f1783768e37c5e00015bdf1780768e37c5f6c4a38ced780768e33b5e0dda38ced7cb128e37c5f2c4a38c003cb126937c5e000143c0038003693000f6c49a4ced7db128e3
noncomputable def c3801tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2403168532442) c3801trl c3801trr
noncomputable def c3801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31809602702) c3801tl c3801tr
noncomputable def c3801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xdeed81db189601bb0076b6252c480018000), (unpackWindows 7 3 5 0x117c5af8be2f3b5e03b40038000), c3801t⟩
theorem c3801tll_closed : every (GhostNGram.checkLocal c3801M c3801S 2) c3801tll.values = true := by
  decide +kernel
theorem c3801tlr_closed : every (GhostNGram.checkLocal c3801M c3801S 2) c3801tlr.values = true := by
  decide +kernel
theorem c3801tl_closed : every (GhostNGram.checkLocal c3801M c3801S 2) c3801tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2403271543101) c3801tll c3801tlr (by decide +kernel) c3801tll_closed c3801tlr_closed
theorem c3801trl_closed : every (GhostNGram.checkLocal c3801M c3801S 2) c3801trl.values = true := by
  decide +kernel
theorem c3801trr_closed : every (GhostNGram.checkLocal c3801M c3801S 2) c3801trr.values = true := by
  decide +kernel
theorem c3801tr_closed : every (GhostNGram.checkLocal c3801M c3801S 2) c3801tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2403168532442) c3801trl c3801trr (by decide +kernel) c3801trl_closed c3801trr_closed
theorem c3801t_closed : every (GhostNGram.checkLocal c3801M c3801S 2) c3801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31809602702) c3801tl c3801tr (by decide +kernel) c3801tl_closed c3801tr_closed
noncomputable def c3801 : VerifiedNonhalting4 := ⟨c3801M,
  GhostNGram.check_neverHalts c3801M c3801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3801t_closed)⟩
noncomputable def c3802M : Machine 4 := unpackMachine4 12389499217
noncomputable def c3802tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x85f8400001c08000700361a3d2472400001c0a11c900000702000018694100400000d86941d0000000000c0073cb00000300000000003100401cf0000d82d
noncomputable def c3802tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x971671f5a00024c59c7d6897e131671f5a85f84c59c7d6897e100031f5a00001a5041c0801cf00000b0e0073c361a454a17e100031f5a
noncomputable def c3802tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 3213058) c3802tll c3802tlr
noncomputable def c3802trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x7167161f453440000303c00070000cf130001d86943c4df8470000090385f85c59c7d68f4530000d1621c91c0000240c000059c58903
noncomputable def c3802trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1f85f59c5a1730097c031685cdf85f00c5a1730097d671685cc73d100c59c4f0001d671670fcf453000316470073cc59c591c73d10036136b
noncomputable def c3802tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 554561882300723) c3802trl c3802trr
noncomputable def c3802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 166994526019418) c3802tl c3802tr
noncomputable def c3802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x71670c59c0d86800d859c58031661a50000c0000c0000), (unpackWindows 14 3 6 0x85f8497e17e17c025f3d14c73d10073e11c92472400097e11c72470001c0000), c3802t⟩
theorem c3802tll_closed : every (GhostNGram.checkLocal c3802M c3802S 2) c3802tll.values = true := by
  decide +kernel
theorem c3802tlr_closed : every (GhostNGram.checkLocal c3802M c3802S 2) c3802tlr.values = true := by
  decide +kernel
theorem c3802tl_closed : every (GhostNGram.checkLocal c3802M c3802S 2) c3802tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 3213058) c3802tll c3802tlr (by decide +kernel) c3802tll_closed c3802tlr_closed
theorem c3802trl_closed : every (GhostNGram.checkLocal c3802M c3802S 2) c3802trl.values = true := by
  decide +kernel
theorem c3802trr_closed : every (GhostNGram.checkLocal c3802M c3802S 2) c3802trr.values = true := by
  decide +kernel
theorem c3802tr_closed : every (GhostNGram.checkLocal c3802M c3802S 2) c3802tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 554561882300723) c3802trl c3802trr (by decide +kernel) c3802trl_closed c3802trr_closed
theorem c3802t_closed : every (GhostNGram.checkLocal c3802M c3802S 2) c3802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 166994526019418) c3802tl c3802tr (by decide +kernel) c3802tl_closed c3802tr_closed
noncomputable def c3802 : VerifiedNonhalting4 := ⟨c3802M,
  GhostNGram.check_neverHalts c3802M c3802S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3802t_closed)⟩
noncomputable def c3803M : Machine 4 := unpackMachine4 14949499217
noncomputable def c3803tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe01d2cd4003cad2b35000f4b4acd62f88003a2501da000e895af88003a257c5e000f0b40005a5691d00012b4880400052d22018bd6000060000000001803b520000601f1480001800000000c8040000e9691d
noncomputable def c3803tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xed78f12b453b5f4b4ad15f17d2d2b453b5f2b4ad15af8807893d8be201e24f5f17cad2b456be23a5a4f62f8e25693d01da3a5a4f4076e25693d6be3695a4f62f8da5693d6be3895a4f62f88e9693d
noncomputable def c3803tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31904327997) c3803tll c3803tlr
noncomputable def c3803trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6be201e1f29af88e967ca8be23a59f2a2f8e2567ca01db8959f29af8e2567ca01da3a59f29af8da567ca8be20001238076da567ca00016910e08ed78074b457c5e01d2d14000006438201da000123a2f8da567ca
noncomputable def c3803trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1f1780038e33b5e01d236df1780748db3b5e3c4a36ced7d2d28db7c5f4b4a36df178f128db3b5f2b4a36c003cad2693000f4b49a4df17800058f6be2000df4a2f880037d2000e000da4df17cad28db
noncomputable def c3803tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2403168913354) c3803trl c3803trr
noncomputable def c3803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2136627817285) c3803tl c3803tr
noncomputable def c3803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3c0e96c4ad695803a0f12a5a52b480018000), (unpackWindows 7 3 5 0x117c5af8be2f3b5e03b40038000), c3803t⟩
theorem c3803tll_closed : every (GhostNGram.checkLocal c3803M c3803S 2) c3803tll.values = true := by
  decide +kernel
theorem c3803tlr_closed : every (GhostNGram.checkLocal c3803M c3803S 2) c3803tlr.values = true := by
  decide +kernel
theorem c3803tl_closed : every (GhostNGram.checkLocal c3803M c3803S 2) c3803tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31904327997) c3803tll c3803tlr (by decide +kernel) c3803tll_closed c3803tlr_closed
theorem c3803trl_closed : every (GhostNGram.checkLocal c3803M c3803S 2) c3803trl.values = true := by
  decide +kernel
theorem c3803trr_closed : every (GhostNGram.checkLocal c3803M c3803S 2) c3803trr.values = true := by
  decide +kernel
theorem c3803tr_closed : every (GhostNGram.checkLocal c3803M c3803S 2) c3803tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2403168913354) c3803trl c3803trr (by decide +kernel) c3803trl_closed c3803trr_closed
theorem c3803t_closed : every (GhostNGram.checkLocal c3803M c3803S 2) c3803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2136627817285) c3803tl c3803tr (by decide +kernel) c3803tl_closed c3803tr_closed
noncomputable def c3803 : VerifiedNonhalting4 := ⟨c3803M,
  GhostNGram.check_neverHalts c3803M c3803S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3803t_closed)⟩
noncomputable def c3804M : Machine 4 := unpackMachine4 16229499217
noncomputable def c3804tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe01db0f4003d314c3d000f6c530f5f198003b2500003b628740778003b259c66000ec940005b142010000000c80400053142019c760001a4000000001803bd2000060233480001809c5600008040006298a1d
noncomputable def c3804tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8ce36c53136338d314c4d3be36c53136338b6d4c4d9c663b62914ef8b6d4c4d3be34c531340778ed8a457c678a62916719e298a459c676a6291671981b6a4501df6a62915f19da98a4501df8a62915f198ed8a45
noncomputable def c3804tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2137150679621) c3804tll c3804tlr
noncomputable def c3804trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1de3b62349f19e2988d29c678a6234a719da988d201df6a62349f19da988d201df8a62349f1981b68d28ce200136ba71980004b600018a10e0a3388076c4d8ce20036db4000006438201de000123a71981b68d2
noncomputable def c3804trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8ce201da78e338db149e33be201da78e338d3149e38ce2db5278cef8d3149e33be36c5278e338800d9db000f4c51e4c003db147938ce2000163e7198ed88d27c66000e36a71980038da000e000de4cef8b6d49e3
noncomputable def c3804tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2137164450002) c3804trl c3804trr
noncomputable def c3804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1028779371597) c3804tl c3804tr
noncomputable def c3804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x3b6314c5a98036c01dad8a53146da800340018000), (unpackWindows 7 3 5 0x138cdf19c6713be203bc0038000), c3804t⟩
theorem c3804tll_closed : every (GhostNGram.checkLocal c3804M c3804S 2) c3804tll.values = true := by
  decide +kernel
theorem c3804tlr_closed : every (GhostNGram.checkLocal c3804M c3804S 2) c3804tlr.values = true := by
  decide +kernel
theorem c3804tl_closed : every (GhostNGram.checkLocal c3804M c3804S 2) c3804tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2137150679621) c3804tll c3804tlr (by decide +kernel) c3804tll_closed c3804tlr_closed
theorem c3804trl_closed : every (GhostNGram.checkLocal c3804M c3804S 2) c3804trl.values = true := by
  decide +kernel
theorem c3804trr_closed : every (GhostNGram.checkLocal c3804M c3804S 2) c3804trr.values = true := by
  decide +kernel
theorem c3804tr_closed : every (GhostNGram.checkLocal c3804M c3804S 2) c3804tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2137164450002) c3804trl c3804trr (by decide +kernel) c3804trl_closed c3804trr_closed
theorem c3804t_closed : every (GhostNGram.checkLocal c3804M c3804S 2) c3804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1028779371597) c3804tl c3804tr (by decide +kernel) c3804tl_closed c3804tr_closed
noncomputable def c3804 : VerifiedNonhalting4 := ⟨c3804M,
  GhostNGram.check_neverHalts c3804M c3804S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3804t_closed)⟩
noncomputable def c3805M : Machine 4 := unpackMachine4 17509499217
noncomputable def c3805tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9c5a0000e080038076c3d49d20000e09a74800038200016c508040000ed8a1d00000000600ef580001800000000c8040778003b2d
noncomputable def c3805tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3be201da78e338800068f000e000de4c003db147937c66000e368e93800048300018a10e08077800058e01de3b6234a2d38000483
noncomputable def c3805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c3805tl c3805tr
noncomputable def c3805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xed800ed6c500018000), (unpackWindows 11 3 5 0xf8ce3389df101df38b5a74a4e98b4e749c0038000), c3805t⟩
theorem c3805tl_closed : every (GhostNGram.checkLocal c3805M c3805S 2) c3805tl.values = true := by
  decide +kernel
theorem c3805tr_closed : every (GhostNGram.checkLocal c3805M c3805S 2) c3805tr.values = true := by
  decide +kernel
theorem c3805t_closed : every (GhostNGram.checkLocal c3805M c3805S 2) c3805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c3805tl c3805tr (by decide +kernel) c3805tl_closed c3805tr_closed
noncomputable def c3805 : VerifiedNonhalting4 := ⟨c3805M,
  GhostNGram.check_neverHalts c3805M c3805S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3805t_closed)⟩
noncomputable def c3806M : Machine 4 := unpackMachine4 18789499217
noncomputable def c3806tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x190e080038076c3d49d20000e0a2d4800038200016c508040000ed8a1d00000000600ef580001800000000c8040778003b2d
noncomputable def c3806tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3be201da78e338800068f000e000de4c003db147933a4e000120da93800048301de00016380778ed88d27c66000e36a7168000483
noncomputable def c3806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 103302018) c3806tl c3806tr
noncomputable def c3806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xed800ed6c500018000), (unpackWindows 11 3 5 0xf8ce3389df101df38b62d4a4e96a4e749c0038000), c3806t⟩
theorem c3806tl_closed : every (GhostNGram.checkLocal c3806M c3806S 2) c3806tl.values = true := by
  decide +kernel
theorem c3806tr_closed : every (GhostNGram.checkLocal c3806M c3806S 2) c3806tr.values = true := by
  decide +kernel
theorem c3806t_closed : every (GhostNGram.checkLocal c3806M c3806S 2) c3806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 103302018) c3806tl c3806tr (by decide +kernel) c3806tl_closed c3806tr_closed
noncomputable def c3806 : VerifiedNonhalting4 := ⟨c3806M,
  GhostNGram.check_neverHalts c3806M c3806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3806t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
